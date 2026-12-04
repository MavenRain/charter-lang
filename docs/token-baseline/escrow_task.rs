//! The token baseline task (S9 U5, Q-S9-7, docs/TOKEN-BASELINE.md).
//!
//! One escrow run in 4 steps. The tally and the FROST check are library
//! calls: `fhe::tally` counts the encrypted votes, and `frost::verify`
//! checks the group signature on the withdraw nonce. The library API is a
//! sketch.

use std::collections::{BTreeMap, BTreeSet};

#[derive(Clone, Copy, PartialEq, Eq, PartialOrd, Ord)]
pub struct Address(u64);

#[derive(Clone, Copy)]
pub enum Decision {
    Release,
    Refund,
    Hold,
}

pub struct Claim {
    payer: Address,
    payee: Address,
    amount: u64,
}

pub struct State {
    members: BTreeSet<Address>,
    threshold: u64,
    fhe_key: fhe::PublicKey,
    claims: BTreeMap<u64, Claim>,
    votes: BTreeMap<u64, Vec<fhe::Ciphertext>>,
    credit: BTreeMap<Address, u64>,
    next_claim: u64,
}

/// A step that stops: the state does not change.
pub enum Stop {
    UnknownMember,
    UnknownClaim,
    BadSignature,
    CreditTooSmall,
}

impl State {
    /// Step 1: the payer deposits the amount for the payee.
    pub fn deposit(&mut self, payer: Address, payee: Address, amount: u64) {
        self.claims.insert(self.next_claim, Claim { payer, payee, amount });
        self.votes.insert(self.next_claim, Vec::new());
        self.next_claim += 1;
    }

    /// Step 2: the member votes Release on the claim u.
    pub fn vote(&mut self, member: Address, u: u64) -> Result<(), Stop> {
        self.members.contains(&member).then_some(()).ok_or(Stop::UnknownMember)?;
        let ballot = fhe::encrypt(&self.fhe_key, Decision::Release);
        self.votes.get_mut(&u).ok_or(Stop::UnknownClaim)?.push(ballot);
        Ok(())
    }

    /// Step 3: the tally of the votes on the claim u decides it.
    pub fn settle(&mut self, u: u64) -> Result<(), Stop> {
        let claim = self.claims.get(&u).ok_or(Stop::UnknownClaim)?;
        let tally = fhe::tally(self.votes.get(&u).ok_or(Stop::UnknownClaim)?, 3);
        let to = match () {
            _ if tally.count(Decision::Release) >= self.threshold => Some(claim.payee),
            _ if tally.count(Decision::Refund) >= self.threshold => Some(claim.payer),
            _ => None,
        };
        let amount = claim.amount;
        to.into_iter().for_each(|to| {
            *self.credit.entry(to).or_insert(0) += amount;
            self.claims.remove(&u);
            self.votes.remove(&u);
        });
        Ok(())
    }

    /// Step 4: a takes the amount n only when the group signature sig on
    /// the nonce i verifies under the group key vk.
    pub fn withdraw(&mut self, vk: &frost::VKey, sig: &frost::Sig, i: u64, a: Address, n: u64) -> Result<(Address, u64, u64), Stop> {
        frost::verify(vk, &i.to_le_bytes(), sig).then_some(()).ok_or(Stop::BadSignature)?;
        let credit = self.credit.get_mut(&a).filter(|c| **c >= n).ok_or(Stop::CreditTooSmall)?;
        *credit -= n;
        Ok((a, n, i))
    }
}

/// The 4 steps in order: each step runs on the state after the step before.
pub fn escrow_run(s: &mut State, p: Address, q: Address, amount: u64, m: Address, vk: &frost::VKey, sig: &frost::Sig, n: u64) -> Result<(Address, u64, u64), Stop> {
    s.deposit(p, q, amount);
    s.vote(m, 0)?;
    s.settle(0)?;
    s.withdraw(vk, sig, 0, q, n)
}
