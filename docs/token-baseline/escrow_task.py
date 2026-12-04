"""The token baseline task (S9 U5, Q-S9-7, docs/TOKEN-BASELINE.md).

One escrow run in 4 steps. The tally and the FROST check are library
calls: fhe.tally counts the encrypted votes, and frost.verify checks the
group signature on the withdraw nonce. The library API is a sketch.
"""
from dataclasses import dataclass, field

import fhe
import frost

RELEASE, REFUND, HOLD = 0, 1, 2


@dataclass
class Claim:
    payer: str
    payee: str
    amount: int


@dataclass
class State:
    members: set
    threshold: int
    fhe_key: fhe.PublicKey
    claims: dict = field(default_factory=dict)
    votes: dict = field(default_factory=dict)
    credit: dict = field(default_factory=dict)
    next_claim: int = 0


class Stop(Exception):
    """A step that stops: the state does not change."""


def deposit(s: State, payer: str, payee: str, amount: int) -> None:
    """Step 1: the payer deposits the amount for the payee."""
    s.claims[s.next_claim] = Claim(payer, payee, amount)
    s.votes[s.next_claim] = []
    s.next_claim += 1


def vote(s: State, member: str, u: int) -> None:
    """Step 2: the member votes Release on the claim u."""
    if member not in s.members or u not in s.claims:
        raise Stop("unknown member or claim")
    s.votes[u].append(fhe.encrypt(s.fhe_key, RELEASE))


def settle(s: State, u: int) -> None:
    """Step 3: the tally of the votes on the claim u decides it."""
    if u not in s.claims:
        raise Stop("unknown claim")
    counts = fhe.tally(s.votes[u], 3)
    if counts[RELEASE] >= s.threshold:
        to = s.claims[u].payee
    elif counts[REFUND] >= s.threshold:
        to = s.claims[u].payer
    else:
        return
    s.credit[to] = s.credit.get(to, 0) + s.claims[u].amount
    del s.claims[u]
    del s.votes[u]


def withdraw(s: State, vk: frost.VKey, sig: frost.Sig, i: int, a: str, n: int) -> tuple:
    """Step 4: a takes the amount n only when the group signature sig on
    the nonce i verifies under the group key vk."""
    if not frost.verify(vk, i.to_bytes(8, "little"), sig):
        raise Stop("bad signature")
    if s.credit.get(a, 0) < n:
        raise Stop("credit too small")
    s.credit[a] -= n
    return (a, n, i)


def escrow_run(s: State, p: str, q: str, amount: int, m: str, vk: frost.VKey, sig: frost.Sig, n: int) -> tuple:
    """The 4 steps in order: each step runs on the state after the step before."""
    deposit(s, p, q, amount)
    vote(s, m, 0)
    settle(s, 0)
    return withdraw(s, vk, sig, 0, q, n)
