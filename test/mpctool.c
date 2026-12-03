/* The MPC key set rows (S6b U4b, Q-S6-17 (a)): `make check-mpc` builds this
 * tool with cc -O2. It is not in `make check`: the 5 parties make the full
 * key set (the KSK, the BSK, pk, the cast KSK and the 812 MB squash BSK) in
 * about 190 s at cc -O2. A coin toss gives the masks DRBG, tkeygen_shares
 * deals the key bits and tkeygen_keys makes the public keys from the
 * shares. The check keys are the clear keys from the shares of all 5 parties
 * (the Lagrange combine at 0). Each row uses an MPC key: the key switch, the
 * PBS, the pk encryption and the cast, and the squash PBS must give the
 * clear value. The squash GGSW row opens one row of the MPC squash BSK and
 * checks its noise bound. U4c (Q-S6-18 (a)): the S5 chain through fhe_eval
 * under the MPC keys, and the threshold decryption of the squash PBS outputs
 * with the MPC squash key shares. U5 (Q-S6-6 (c), Q-S6-19 (b), Q-S6-20 (a)): a
 * second MPC key set (epoch e+1) and the masked re-encryption of 4 blocks of m
 * and the 32 blocks of the credit q2 from epoch e to epoch e+1. S8b U5 (D444):
 * authenticated Ed25519 rosters per epoch, commit-agree-reveal coin toss,
 * per-phase signed digest chains and degree-t checks, and fault recovery under
 * 0, 1, 2 cheaters plus quorum abort at 3 cheaters. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#include "front/ed25519.h"
#include "front/fhe.h"
#include "front/mpcbcast.h"
#include "front/mpcfault.h"
#include "front/mpctrans.h"
#include "front/tdec.h"
#include "front/tkeygen.h"

static TfheFft f;
static TkeygenShares s;
static TfheKeys k, clear;
static TfhePke p, pc;
static SquashKey sk;
static int fails;

/* Prints the first 5 FAIL lines and counts all of them. */
static void check(int ok, const char *what, unsigned m) {
  if (!ok) {
    if (fails < 5) printf("FAIL mpc %s %u\n", what, m);
    fails++;
  }
}

static double since(clock_t c0) {
  return (double)(clock() - c0) / CLOCKS_PER_SEC;
}

/* The clear key bits from the shares of the 5 parties (SHARES[(i - 1) N +
 * j], the Lagrange coefficients LAMBDA of {1, ..., 5}). Each bit must be 0
 * or 1. Returns the count of the bad bits. */
static unsigned open_key(uint64_t *bit, const TshareFe *shares, size_t n, const TshareFe lambda[TSHARE_PARTIES]) {
  unsigned bad = 0, i;
  size_t j;
  for (j = 0; j < n; j++) {
    TshareFe v = tshare_from_u64(0);
    for (i = 0; i < TSHARE_PARTIES; i++) v = tshare_add(v, tshare_mul(lambda[i], shares[i * n + j]));
    bit[j] = tshare_eq(v, tshare_from_u64(1)) ? 1u : 0u;
    if (!tshare_eq(v, tshare_from_u64(bit[j]))) bad++;
  }
  return bad;
}

/* body - <mask, key> under the squash LWE key (poly 0, then poly 1). */
static Squash128 phase(const Squash128 *ct, const SquashKey *key) {
  Squash128 v = ct[SQUASH_BIG_N];
  unsigned i, j;
  for (i = 0; i < SQUASH_GLWE_K; i++)
    for (j = 0; j < SQUASH_POLY_N; j++)
      if (key->s[i][j] != 0) v = squash_sub(v, ct[i * SQUASH_POLY_N + j]);
  return v;
}

/* Threshold decryption of (MASK, BODY) by the M parties in SUBSET (the form
 * of checktool.c tdec_run): party i holds the shares at (i - 1) 4096; each
 * party in SUBSET also deals a flood noise. */
static int tdec_run(Squash128 *phase, TshareFe *partial, const TshareFe *shares, const Squash128 *mask, Squash128 body,
                    const unsigned *subset, unsigned m, TfheDrbg *d) {
  static TshareFe noise[TSHARE_PARTIES * TSHARE_PARTIES];
  unsigned i;
  for (i = 0; i < m; i++) tdec_flood(noise + i * TSHARE_PARTIES, d);
  for (i = 0; i < m; i++)
    if (!tdec_partial(partial + i, shares + (size_t)(subset[i] - 1) * SQUASH_BIG_N, mask, noise, m, subset[i]))
      return 0;
  return tdec_combine(phase, body, partial, subset, m);
}

/* The S5 chain under the MPC keys (checktool.c fhe_chain_rows, no node and no
 * Wasm): the C pk encryption of the 18 client lines, the C cast of the 113
 * used slots with the MPC cast KSK, then tally4, tally3 (run A), theta, amd,
 * settle, credit and withdraw (runs B to E) through fhe_eval with the MPC KSK
 * and BSK. Each input decrypts to the S5 plan; each output decrypts to f of
 * the decrypted inputs and to the plan. */
enum { CHAIN_LINES = 18, CHAIN_CASTS = 113, CHAIN_DEC = 0, CHAIN_BALLOT = 28, CHAIN_Q = 49, CHAIN_P = 81 };
static const unsigned chain_dec[7] = {0, 0, 0, 1, 1, 2, 3};
static const unsigned chain_ballot[7] = {0, 0, 0, 0, 1, 1, 2};
static const uint64_t chain_radix[2] = {0x00000000FFFFFFFFu, 0x123456789ABCDEF0u};
typedef struct ChainStage {
  FheKind kind;
  unsigned ni, no;
  const char *name[7];
  uint64_t plan[7];
} ChainStage;
static const ChainStage chain_stage[5] = {
  {FHE_THETA, 3, 1, {"cRel", "cRef", "t", "d"}, {3, 2, 3, 0}},
  {FHE_AMD, 4, 1, {"cAdopt", "cReject", "tA", "slack", "code"}, {4, 2, 4, 3, 0}},
  {FHE_SETTLE, 1, 3, {"d", "r", "rf", "z"}, {0, 1, 0, 1}},
  {FHE_CREDIT, 5, 2, {"q", "p", "r", "rf", "amount", "q2", "p2"},
   {0x00000000FFFFFFFFu, 0x123456789ABCDEF0u, 1, 0, 1, 0x0000000100000000u, 0x123456789ABCDEF0u}},
  {FHE_WITHDRAW, 2, 2, {"a", "amount", "ok", "a2"}, {0x0000000100000000u, 0x00000000FFFFFFFFu, 1, 1}}};
static FheEval ev;
static FheLuts luts;
static TfheRadixLuts radix_luts;
static FheCircuit circ;
static TfheRadix rin[2], count[7], chain_out[5][3];
static uint64_t bin[FHE_INPUTS][TFHE_BLOCK_WORDS], param[FHE_INPUTS];
static uint64_t chain_cast[CHAIN_CASTS][TFHE_BLOCK_WORDS];
static unsigned chain_pbs;

/* The used slots of client line LINE: 4 (DecE), 3 (BallotA) or 16 (q, p). */
static unsigned chain_width(unsigned line) {
  return line < 7u ? 4u : line < 14u ? 3u : (unsigned)TFHE_PLAIN;
}

/* The 16 messages of client line LINE: a ballot has 1 at its choice; lines 14
 * to 17 are the 2-bit digits of q and p, low digit first. */
static void chain_list(uint8_t m[TFHE_PLAIN], unsigned line) {
  const unsigned w = chain_width(line), half = line < 14u ? 0u : line - 14u;
  const unsigned choice = line < 7u ? chain_dec[line] : line < 14u ? chain_ballot[line - 7u] : 0u;
  unsigned j;
  for (j = 0; j < TFHE_PLAIN; j++)
    m[j] = (uint8_t)(line < 14u ? (uint64_t)(j < w && j == choice)
                                : (chain_radix[half / 2u] >> (2u * (16u * (half % 2u) + j))) & 3u);
}

/* Output I of stage KIND on the decrypted inputs V (the stream order). */
static uint64_t chain_f(FheKind kind, const uint64_t *v, unsigned i) {
  const uint64_t settle[3] = {v[0] == 0u, v[0] == 1u, v[0] <= 1u};
  return kind == FHE_THETA    ? (v[2] <= v[0] ? 0u : v[2] <= v[1] ? 1u : 2u)
         : kind == FHE_AMD    ? (v[2] <= v[0] ? 0u : v[3] < v[1] ? 1u : 2u)
         : kind == FHE_SETTLE ? settle[i % 3u]
         : kind == FHE_CREDIT ? v[i % 2u] + v[2u + i % 2u] * v[4]
         : i == 0             ? (uint64_t)(v[1] <= v[0])
                              : v[1] <= v[0] ? v[0] - v[1] : v[0];
}

/* The decode of block B under the opened big key. */
static uint64_t value(const uint64_t *b) {
  return tfhe_decode(tfhe_lwe_phase(b, clear.glwe_key, TFHE_BIG_N));
}

/* One chain row of circuit circ: value NAME I (TAG " (1.1)": against f). */
static void chain_check(int ok, const char *name, unsigned i, const char *tag, uint64_t got, uint64_t want) {
  if (!ok && fails < 5)
    printf("FAIL mpc chain %s: %s %u%s = 0x%llx, want 0x%llx\n", circ.name, name, i, tag, (unsigned long long)got,
           (unsigned long long)want);
  fails += !ok;
}

/* Output I of the last fhe_eval of circ (a block output goes to block 0). */
static void chain_get(TfheRadix *r, unsigned i) {
  if (circ.out[i].slot == FHE_RADIX_REG)
    *r = ev.radix[circ.out[i].index];
  else
    memcpy(r->block[0], ev.block[circ.out[i].index], sizeof r->block[0]);
}

/* The C pk encryption of each line under the MPC pk, then the expand and the
 * MPC cast of each used slot: each cast decrypts to its slot. */
static void chain_casts(TfheDrbg *d) {
  static uint64_t mask[TFHE_POLY_N], body[TFHE_PLAIN], ct[TFHE_BIG_N + 1];
  uint8_t m[TFHE_PLAIN];
  unsigned line, j, n = 0;
  for (line = 0; line < CHAIN_LINES; line++) {
    chain_list(m, line);
    tfhe_pke_encrypt(mask, body, &p, m, TFHE_PLAIN, d);
    for (j = 0; j < chain_width(line); j++, n++) {
      tfhe_pke_expand(ct, mask, body[j], j);
      tfhe_pke_cast(&f, chain_cast[n], ct, &p, &clear);
      check(value(chain_cast[n]) == m[j], "chain cast of slot", n);
    }
  }
}

/* Run A, tally T (0 tally4, 1 tally3) on the cast ballot blocks: count j
 * decrypts to the sum of the decrypted bits j and to the plan. */
static void chain_tally(unsigned t) {
  const unsigned options = t == 0 ? 4u : 3u, base = t == 0 ? CHAIN_DEC : CHAIN_BALLOT;
  TfheRadix *out = count + (t == 0 ? 0u : 4u);
  uint64_t sum[4] = {0}, plan[4] = {0}, got;
  unsigned i, j;
  int ok = fhe_build(&circ, t == 0 ? FHE_TALLY4 : FHE_TALLY3, 7) && circ.outs == options;
  check(ok, "chain tally build", t);
  if (!ok) return;
  ev.bin = (const uint64_t(*)[TFHE_BLOCK_WORDS])(chain_cast + base);
  fhe_eval(&ev, &circ);
  ev.bin = (const uint64_t(*)[TFHE_BLOCK_WORDS])bin;
  chain_pbs += ev.pbs;
  for (i = 0; i < 7u; i++) {
    plan[t == 0 ? chain_dec[i] : chain_ballot[i]]++;
    for (j = 0; j < options; j++) sum[j] += value(chain_cast[base + i * options + j]);
  }
  for (j = 0; j < options; j++) {
    chain_get(out + j, j);
    got = tfhe_radix_decrypt(out + j, &clear);
    chain_check(got == sum[j], "count", j, " (1.1)", got, sum[j]);
    chain_check(got == plan[j], "count", j, "", got, plan[j]);
  }
}

/* Stage S on rin and bin: the params from the plan, the decrypted inputs in
 * V (radixes, blocks, params), fhe_eval, the outputs in chain_out[S]. */
static void chain_stage_row(unsigned s) {
  const ChainStage *st = &chain_stage[s];
  uint64_t v[7], f_v;
  unsigned i, n = 0;
  int ok = fhe_build(&circ, st->kind, 7) && circ.radix_ins + circ.block_ins + circ.params == st->ni &&
           circ.radix_ins <= 2u && circ.outs == st->no;
  check(ok, "chain stage build", s);
  if (!ok) return;
  for (i = 0; i < circ.params; i++) param[i] = st->plan[st->ni - circ.params + i];
  for (i = 0; i < circ.radix_ins; i++) v[n++] = tfhe_radix_decrypt(&rin[i], &clear);
  for (i = 0; i < circ.block_ins; i++) v[n++] = value(bin[i]);
  for (i = 0; i < circ.params; i++) v[n++] = param[i];
  for (i = 0; i < st->ni; i++) chain_check(v[i] == st->plan[i], st->name[i], i, "", v[i], st->plan[i]);
  fhe_eval(&ev, &circ);
  chain_pbs += ev.pbs;
  for (i = 0; i < st->no; i++) {
    chain_get(&chain_out[s][i], i);
    v[st->ni + i] = circ.out[i].slot == FHE_RADIX_REG ? tfhe_radix_decrypt(&chain_out[s][i], &clear)
                                                      : value(chain_out[s][i].block[0]);
  }
  for (i = 0; i < st->no; i++) {
    f_v = chain_f(st->kind, v, i);
    chain_check(v[st->ni + i] == f_v, st->name[st->ni + i], i, " (1.1)", v[st->ni + i], f_v);
    chain_check(v[st->ni + i] == st->plan[st->ni + i], st->name[st->ni + i], i, "", v[st->ni + i],
                st->plan[st->ni + i]);
  }
}

/* The casts, run A, then runs B to E in the checktool.c chain_stage_rows
 * order (which output feeds which input). */
static void chain_rows(TfheDrbg *d) {
  unsigned c;
  tfhe_radix_luts(&radix_luts);
  fhe_luts(&luts);
  ev.f = &f;
  ev.k = &clear;
  ev.rl = &radix_luts;
  ev.l = &luts;
  ev.rin = rin;
  ev.bin = (const uint64_t(*)[TFHE_BLOCK_WORDS])bin;
  ev.param = param;
  chain_casts(d);
  chain_tally(0);
  chain_tally(1);
  rin[0] = count[0];
  rin[1] = count[1];
  chain_stage_row(0);
  rin[0] = count[4];
  rin[1] = count[5];
  chain_stage_row(1);
  memcpy(bin[0], chain_out[0][0].block[0], sizeof bin[0]);
  chain_stage_row(2);
  for (c = 0; c < TFHE_RADIX_BLOCKS; c++) {
    memcpy(rin[0].block[c], chain_cast[CHAIN_Q + c], sizeof rin[0].block[c]);
    memcpy(rin[1].block[c], chain_cast[CHAIN_P + c], sizeof rin[1].block[c]);
  }
  memcpy(bin[0], chain_out[2][0].block[0], sizeof bin[0]);
  memcpy(bin[1], chain_out[2][1].block[0], sizeof bin[1]);
  chain_stage_row(3);
  rin[0] = chain_out[3][0];
  chain_stage_row(4);
}

/* The masked re-encryption at enact (S6b U5, Q-S6-6 (c)): blocks 0 to 3 are
 * Enc_{pk_e}(m) for m = 0 to 3 (cast), blocks 4 to 35 are the credit output
 * q2 of the chain (Q-S6-20 (a); stage 3, plan entry 5). Member j (party j + 1
 * of epoch e) draws a mask r_j in 0 to 3 and a 32-byte salt for each block
 * from its DRBG and commits sha512 (j + 1, block, r_j, salt) before the e+1
 * keygen. */
enum { REENC_M = 4, REENC_BLOCKS = REENC_M + TFHE_RADIX_BLOCKS, REENC_SALT = 32, REENC_CREDIT = 3, REENC_Q2 = 5 };
static TkeygenShares s_next;
static TfheKeys k_next;
static TfhePke p_next;
static uint8_t reenc_r[TSHARE_PARTIES][REENC_BLOCKS], reenc_salt[TSHARE_PARTIES][REENC_BLOCKS][REENC_SALT];
static uint8_t reenc_commit[TSHARE_PARTIES][REENC_BLOCKS][SHA512_BYTES];
static uint8_t reenc_clear[REENC_BLOCKS], reenc_open[REENC_BLOCKS];
static uint64_t reenc_acc[REENC_BLOCKS][TFHE_BLOCK_WORDS], reenc_lut[TFHE_POLY_N];
static uint64_t reenc_mask[TFHE_POLY_N], reenc_body[REENC_BLOCKS];

/* sha512 (j + 1, B, R, the salt of member J and block B). */
static void reenc_digest(uint8_t digest[SHA512_BYTES], unsigned j, unsigned b, uint8_t r) {
  uint8_t in[3 + REENC_SALT];
  in[0] = (uint8_t)(j + 1u);
  in[1] = (uint8_t)b;
  in[2] = r;
  memcpy(in + 3, reenc_salt[j][b], REENC_SALT);
  sha512(in, sizeof in, digest);
}

/* The masks, the salts and the commitments of the 5 members. */
static void reenc_masks(TfheDrbg party[TSHARE_PARTIES]) {
  unsigned j, b, i;
  for (j = 0; j < TSHARE_PARTIES; j++)
    for (b = 0; b < REENC_BLOCKS; b++) {
      reenc_r[j][b] = (uint8_t)(tfhe_drbg_bytes(&party[j], 1) % TFHE_MSG_MOD);
      for (i = 0; i < REENC_SALT; i++) reenc_salt[j][b][i] = (uint8_t)tfhe_drbg_bytes(&party[j], 1);
      reenc_digest(reenc_commit[j][b], j, b, reenc_r[j][b]);
    }
}

/* OUT = the cast of entry B of the pk chunk (reenc_mask, reenc_body) under PK
 * to the big key of K. */
static void reenc_cast(uint64_t out[TFHE_BLOCK_WORDS], const TfhePke *pk, const TfheKeys *k, unsigned b) {
  static uint64_t ct[TFHE_BLOCK_WORDS];
  tfhe_pke_expand(ct, reenc_mask, reenc_body[b], b);
  tfhe_pke_cast(&f, out, ct, pk, k);
}

/* Member J adds its masks to the blocks (SUB 0, epoch e) or takes them away
 * (SUB 1, epoch e+1, with a trivial 4): its pk chunk under PK (DRBG D), the
 * cast to the big key of K, the add, then a PBS mod 4 under K (Q-S6-19 (b)).
 * Each PBS input is 3 + 3 = 6 (e) or 3 + 4 = 7 (e+1) or less, level 2. */
static void reenc_member(const TfhePke *pk, const TfheKeys *k, unsigned j, int sub, TfheDrbg *d) {
  static uint64_t out[TFHE_BLOCK_WORDS], pbs[TFHE_BLOCK_WORDS];
  unsigned b;
  tfhe_pke_encrypt(reenc_mask, reenc_body, pk, reenc_r[j], REENC_BLOCKS, d);
  for (b = 0; b < REENC_BLOCKS; b++) {
    reenc_cast(out, pk, k, b);
    if (sub) {
      tfhe_block_scale(out, UINT64_MAX);
      out[TFHE_BIG_N] += tfhe_encode(TFHE_MSG_MOD);
    }
    tfhe_block_add(reenc_acc[b], out);
    tfhe_pbs(&f, pbs, reenc_acc[b], k, reenc_lut);
    memcpy(reenc_acc[b], pbs, sizeof pbs);
  }
}

/* Epoch e: the blocks (each must decrypt to its clear value), the masks of
 * the 5 members, the squash (the e KSK and BSK), then the tdec by {1, 3, 5}
 * or {2, 4, 5} with the e squash shares: the value is (m + r) mod 4, r = sum
 * r_j. The values go to reenc_open. */
static void reenc_rows_e(SquashPbsWork *pw, const SquashBsk *bsk, const unsigned (*subset)[3],
                         TfheDrbg party[TSHARE_PARTIES], TfheDrbg *d) {
  static const uint8_t m[REENC_M] = {0, 1, 2, 3};
  static Squash128 sq[SQUASH_BIG_N + 1];
  const uint64_t q2 = chain_stage[REENC_CREDIT].plan[REENC_Q2];
  TshareFe partial[TSHARE_PARTIES];
  Squash128 tph;
  unsigned b, j, r;
  int ok;
  tfhe_pke_encrypt(reenc_mask, reenc_body, &p, m, REENC_M, d);
  for (b = 0; b < REENC_BLOCKS; b++) {
    if (b < REENC_M) {
      reenc_cast(reenc_acc[b], &p, &clear, b);
      reenc_clear[b] = m[b];
    } else {
      memcpy(reenc_acc[b], chain_out[REENC_CREDIT][0].block[b - REENC_M], sizeof reenc_acc[b]);
      reenc_clear[b] = (uint8_t)((q2 >> (2u * (b - REENC_M))) & 3u);
    }
    check(value(reenc_acc[b]) == reenc_clear[b], "reenc e block", b);
  }
  for (j = 0; j < TSHARE_PARTIES; j++) reenc_member(&p, &clear, j, 0, &party[j]);
  for (b = 0; b < REENC_BLOCKS; b++) {
    for (r = reenc_clear[b], j = 0; j < TSHARE_PARTIES; j++) r += reenc_r[j][b];
    squash_pbs(&f, pw, sq, reenc_acc[b], k.ksk, bsk);
    ok = tdec_run(&tph, partial, &s.squash[0][0], sq, sq[SQUASH_BIG_N], subset[b % 2u], 3, d);
    reenc_open[b] = (uint8_t)tdec_decode(tph);
    check(ok && reenc_open[b] == r % TFHE_MSG_MOD, "reenc e tdec of block", b);
  }
}

/* Epoch e+1: the r_j of each member opens its commitment (r_j + 1 mod 4 does
 * not); Enc_{pk'}(reenc_open) under PK (DRBG D), the cast to the big key of
 * KN, the 5 members take their masks away, the squash (KN and BSK), then the
 * tdec by {1, 3, 5} and {2, 4, 5} with SHARES (the e+1 squash shares): each
 * value is the clear value, and the values of blocks 4 to 35 give q2. */
static void reenc_rows_next(SquashPbsWork *pw, const TfhePke *pk, const TfheKeys *kn, const SquashBsk *bsk,
                            const TshareFe *shares, const unsigned (*subset)[3], TfheDrbg party[TSHARE_PARTIES],
                            TfheDrbg *d) {
  static Squash128 sq[SQUASH_BIG_N + 1];
  uint8_t digest[SHA512_BYTES], wrong[SHA512_BYTES];
  TshareFe partial[TSHARE_PARTIES];
  Squash128 tph;
  uint64_t q2 = 0;
  unsigned b, j, i, v = 0;
  int ok;
  for (j = 0; j < TSHARE_PARTIES; j++)
    for (b = 0; b < REENC_BLOCKS; b++) {
      reenc_digest(digest, j, b, reenc_r[j][b]);
      reenc_digest(wrong, j, b, (uint8_t)((reenc_r[j][b] + 1u) % TFHE_MSG_MOD));
      ok = memcmp(digest, reenc_commit[j][b], SHA512_BYTES) == 0;
      check(ok && memcmp(wrong, reenc_commit[j][b], SHA512_BYTES) != 0, "reenc reveal of block", b);
    }
  tfhe_pke_encrypt(reenc_mask, reenc_body, pk, reenc_open, REENC_BLOCKS, d);
  for (b = 0; b < REENC_BLOCKS; b++) reenc_cast(reenc_acc[b], pk, kn, b);
  for (j = 0; j < TSHARE_PARTIES; j++) reenc_member(pk, kn, j, 1, &party[j]);
  for (b = 0; b < REENC_BLOCKS; b++) {
    squash_pbs(&f, pw, sq, reenc_acc[b], kn->ksk, bsk);
    for (i = 0; i < 2u; i++) {
      ok = tdec_run(&tph, partial, shares, sq, sq[SQUASH_BIG_N], subset[i], 3, d);
      v = tdec_decode(tph);
      check(ok && v == reenc_clear[b], "reenc e+1 tdec of block", b);
    }
    if (b >= REENC_M) q2 |= (uint64_t)(v % TFHE_MSG_MOD) << (2u * (b - REENC_M));
  }
  check(q2 == chain_stage[REENC_CREDIT].plan[REENC_Q2], "reenc e+1 credit q2", 0);
}

/* S8b U5 (D444): authenticated S8b protocol layer for the 2-epoch ceremony.
 * Static committee state is reused across epochs after a fresh init. */
static MpcRoster au_roster;
static MpcPartyNet au_net[TSHARE_PARTIES];
static MpcBus au_bus;
static MpcBcastParty au_bp[TSHARE_PARTIES];

static void put_le16(uint8_t *out, uint16_t v) {
  out[0] = (uint8_t)(v & 0xffu);
  out[1] = (uint8_t)((v >> 8u) & 0xffu);
}

static void put_le32(uint8_t *out, uint32_t v) {
  unsigned i;
  for (i = 0; i < 4u; i++) out[i] = (uint8_t)(v >> (8u * i));
}

static void put_le64(uint8_t *out, uint64_t v) {
  unsigned i;
  for (i = 0; i < 8u; i++) out[i] = (uint8_t)(v >> (8u * i));
}

static void hash_u64_le(Sha512 *st, const uint64_t *words, size_t count) {
  uint8_t buf[512 * 8];
  size_t off = 0;
  while (off < count) {
    size_t n = count - off;
    size_t i;
    if (n > 512u) n = 512u;
    for (i = 0; i < n; i++) put_le64(buf + i * 8u, words[off + i]);
    sha512_update(st, buf, n * 8u);
    off += n;
  }
}

static void hash_sq128_le(Sha512 *st, const Squash128 *words, size_t count) {
  uint8_t buf[256 * 16];
  size_t off = 0;
  while (off < count) {
    size_t n = count - off;
    size_t i;
    if (n > 256u) n = 256u;
    for (i = 0; i < n; i++) {
      put_le64(buf + i * 16u, words[off + i].lo);
      put_le64(buf + i * 16u + 8u, words[off + i].hi);
    }
    sha512_update(st, buf, n * 16u);
    off += n;
  }
}

static void au_committee(MpcRoster *r, MpcPartyNet net[TSHARE_PARTIES], MpcBus *bus,
                         MpcBcastParty bp[TSHARE_PARTIES], uint64_t epoch, uint8_t sess_tag) {
  uint8_t seed[TSHARE_PARTIES][ED25519_KEY_BYTES];
  MpcPartyNet *ptrs[TSHARE_PARTIES];
  unsigned i;
  memset(r, 0, sizeof *r);
  for (i = 0; i < MPC_SESSION_BYTES; i++)
    r->session_id[i] = (uint8_t)(sess_tag ^ (uint8_t)(i * 13u + 7u));
  r->epoch = epoch;
  r->n = TSHARE_PARTIES;
  r->t = TSHARE_THRESHOLD;
  for (i = 0; i < TSHARE_PARTIES; i++) {
    memset(seed[i], (int)(0x30u + sess_tag + i * 17u), ED25519_KEY_BYTES);
    seed[i][0] = (uint8_t)(i + 1u);
    seed[i][31] = sess_tag;
    ed25519_keypair(r->pk[i], seed[i]);
  }
  check(mpctrans_roster_check(r) == MPC_OK, "auth roster check", (unsigned)epoch);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpctrans_party_init(&net[i], r, i + 1u, seed[i]) == MPC_OK, "auth party init", i + 1u);
    ptrs[i] = &net[i];
  }
  mpcbus_init(bus, ptrs);
  for (i = 0; i < TSHARE_PARTIES; i++) mpcbcast_party_init(&bp[i], &net[i]);
}

/* Honest 3-subround VAL broadcast + digest cert chained from H_CHAIN.
 * Parties read only delivered messages in their own MpcBcastParty slots. */
static void au_val_round(const MpcRoster *r, MpcBcastParty bp[TSHARE_PARTIES], MpcBus *bus, uint32_t round,
                         const uint8_t vals[TSHARE_PARTIES][SHA512_BYTES], int require_equal,
                         uint8_t h_chain[SHA512_BYTES], const char *what) {
  MpcMsg msg;
  unsigned i, j;
  int sent;
  for (i = 0; i < TSHARE_PARTIES; i++) mpcbcast_round_begin(&bp[i], round, MPC_KIND_VAL);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_send_val(&bp[i], &msg, 0, vals[i], SHA512_BYTES) == MPC_OK, what, round);
    check(mpcbus_post(bus, &msg) == MPC_OK, what, round);
  }
  check(mpcbus_flush(bus) == 0, what, round);
  for (i = 0; i < TSHARE_PARTIES; i++) check(mpcbcast_step_val(&bp[i]) == 0, what, round);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent) == MPC_OK && sent == 1, what, round);
    check(mpcbus_post(bus, &msg) == MPC_OK, what, round);
  }
  check(mpcbus_flush(bus) == 0, what, round);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_step_relay(&bp[i], 2) == 0, what, round);
    check(mpcbcast_send_relay(&bp[i], &msg, 3, 0, &sent) == MPC_OK && sent == 0, what, round);
    check(mpcbcast_step_relay(&bp[i], 3) == 0, what, round);
    mpcbcast_finalize_round(&bp[i]);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_send_digest(&bp[i], &msg) == MPC_OK, what, round);
    check(mpcbus_post(bus, &msg) == MPC_OK, what, round);
  }
  check(mpcbus_flush(bus) == 0, what, round);
  for (i = 0; i < TSHARE_PARTIES; i++)
    check(mpcbcast_step_digest(&bp[i]) == 0 && bp[i].has_cert, what, round);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_set_cert(&bp[i], &bp[0].cert) == MPC_OK, what, round);
    check(mpcbcast_cert_verify(r, &bp[i].cert, h_chain) == MPC_OK, what, round);
    check(memcmp(bp[i].H, bp[0].H, SHA512_BYTES) == 0, what, round);
    for (j = 0; j < TSHARE_PARTIES; j++) {
      check(bp[i].slot[j].status == MPC_SLOT_DECIDED && bp[i].slot[j].item[0].val_len == SHA512_BYTES &&
                memcmp(bp[i].slot[j].item[0].val, bp[0].slot[j].item[0].val, SHA512_BYTES) == 0,
            what, j);
      if (require_equal)
        check(memcmp(bp[i].slot[j].item[0].val, bp[i].slot[0].item[0].val, SHA512_BYTES) == 0, what, j);
    }
  }
  memcpy(h_chain, bp[0].H, SHA512_BYTES);
}

/* Authenticated commit-agree-reveal coin toss (rounds 1 and 2). Runs the S6b
 * direct toss on copies of PARTY as reference and asserts byte-for-byte
 * agreement on joint and masks DRBG state across all 5 parties. */
static int au_toss(const MpcRoster *r, MpcBcastParty bp[TSHARE_PARTIES], MpcBus *bus,
                   uint8_t joint_out[SHA512_BYTES], TfheDrbg *masks_out, TfheDrbg party[TSHARE_PARTIES],
                   uint8_t h_chain[SHA512_BYTES]) {
  TfheDrbg party_ref[TSHARE_PARTIES], masks_ref, masks_i;
  TkeygenToss toss_ref;
  MpcMsg msg;
  uint8_t h0[SHA512_BYTES], joint_ref[SHA512_BYTES], joint_i[SHA512_BYTES];
  unsigned i;
  int sent, ok = 1;

  memcpy(party_ref, party, sizeof party_ref);
  memset(&toss_ref, 0, sizeof toss_ref);
  memset(&masks_ref, 0, sizeof masks_ref);
  for (i = 1; i <= TSHARE_PARTIES; i++) ok &= tkeygen_toss_draw(&toss_ref, i, &party_ref[i - 1]);
  ok &= tkeygen_toss_check(&toss_ref) && tkeygen_toss_joint(joint_ref, &masks_ref, &toss_ref);
  check(ok, "auth toss reference", (unsigned)r->epoch);

  mpcbcast_H0(h0, r);
  for (i = 0; i < TSHARE_PARTIES; i++) mpcbcast_round_begin(&bp[i], 1, MPC_KIND_TOSS_COMMIT);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_toss_commit(&bp[i], &msg, &party[i]) == MPC_OK, "auth toss commit", i + 1u);
    check(mpcbus_post(bus, &msg) == MPC_OK, "auth toss post commit", i + 1u);
  }
  check(mpcbus_flush(bus) == 0, "auth toss commit flush", (unsigned)r->epoch);
  for (i = 0; i < TSHARE_PARTIES; i++) check(mpcbcast_step_val(&bp[i]) == 0, "auth toss step_val", i + 1u);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_send_relay(&bp[i], &msg, 2, 0, &sent) == MPC_OK && sent == 1, "auth toss echo", i + 1u);
    check(mpcbus_post(bus, &msg) == MPC_OK, "auth toss echo post", i + 1u);
  }
  check(mpcbus_flush(bus) == 0, "auth toss echo flush", (unsigned)r->epoch);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_step_relay(&bp[i], 2) == 0, "auth toss step echo", i + 1u);
    check(mpcbcast_send_relay(&bp[i], &msg, 3, 0, &sent) == MPC_OK && sent == 0, "auth toss ds3", i + 1u);
    check(mpcbcast_step_relay(&bp[i], 3) == 0, "auth toss step ds3", i + 1u);
    mpcbcast_finalize_round(&bp[i]);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_send_digest(&bp[i], &msg) == MPC_OK, "auth toss digest", i + 1u);
    check(mpcbus_post(bus, &msg) == MPC_OK, "auth toss digest post", i + 1u);
  }
  check(mpcbus_flush(bus) == 0, "auth toss digest flush", (unsigned)r->epoch);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_step_digest(&bp[i]) == 0 && bp[i].has_cert && bp[i].toss_agreed, "auth toss cert", i + 1u);
    check(mpcbcast_set_cert(&bp[i], &bp[0].cert) == MPC_OK, "auth toss set_cert", i + 1u);
    check(mpcbcast_cert_verify(r, &bp[i].cert, h0) == MPC_OK, "auth toss cert_verify", i + 1u);
  }
  memcpy(h_chain, bp[0].H, SHA512_BYTES);

  for (i = 0; i < TSHARE_PARTIES; i++) {
    check(mpcbcast_toss_reveal(&bp[i], &msg, 2) == MPC_OK, "auth toss reveal", i + 1u);
    check(mpcbus_post(bus, &msg) == MPC_OK, "auth toss reveal post", i + 1u);
  }
  check(mpcbus_flush(bus) == 0, "auth toss reveal flush", (unsigned)r->epoch);
  for (i = 0; i < TSHARE_PARTIES; i++) check(mpcbcast_step_reveal(&bp[i]) == 0, "auth toss step_reveal", i + 1u);

  for (i = 0; i < TSHARE_PARTIES; i++) {
    memset(&masks_i, 0, sizeof masks_i);
    check(mpcbcast_toss_finish(&bp[i], joint_i, &masks_i) == MPC_OK, "auth toss finish", i + 1u);
    check(memcmp(joint_i, joint_ref, SHA512_BYTES) == 0, "auth toss joint eq ref", i + 1u);
    check(memcmp(&masks_i, &masks_ref, sizeof masks_ref) == 0, "auth toss masks eq ref", i + 1u);
    if (i == 0) {
      memcpy(joint_out, joint_i, SHA512_BYTES);
      *masks_out = masks_i;
    }
  }
  return ok && fails == 0;
}

/* One private-share digest round (each party hashes only its own row) plus a
 * degree-t check on every coefficient via mpcfault_interp from {1, 2, 3}. */
static void au_share_row(const MpcRoster *r, MpcBcastParty bp[TSHARE_PARTIES], MpcBus *bus, uint32_t round,
                         uint16_t row_id, const TshareFe *shares, size_t count, uint8_t h_chain[SHA512_BYTES],
                         const char *row_name) {
  static const unsigned xs[3] = {1, 2, 3};
  uint8_t vals[TSHARE_PARTIES][SHA512_BYTES], hdr[4 + MPC_SESSION_BYTES + 8 + 4 + 1 + 2 + 4], fe[TSHARE_BYTES];
  TshareFe w4[3], w5[3], y0[3], d4, d5;
  unsigned i, b;
  size_t j;

  for (i = 0; i < TSHARE_PARTIES; i++) {
    Sha512 st;
    sha512_init(&st);
    memcpy(hdr, "CHSR", 4);
    memcpy(hdr + 4, r->session_id, MPC_SESSION_BYTES);
    put_le64(hdr + 36, r->epoch);
    put_le32(hdr + 44, round);
    hdr[48] = (uint8_t)(i + 1u);
    put_le16(hdr + 49, row_id);
    put_le32(hdr + 51, (uint32_t)count);
    sha512_update(&st, hdr, sizeof hdr);
    for (j = 0; j < count; j++) {
      tshare_bytes(fe, shares[i * count + j]);
      sha512_update(&st, fe, sizeof fe);
    }
    sha512_final(&st, vals[i]);
  }
  au_val_round(r, bp, bus, round, vals, 0, h_chain, row_name);
  for (i = 0; i < TSHARE_PARTIES; i++)
    check(memcmp(bp[0].slot[i].item[0].val, vals[i], SHA512_BYTES) == 0, row_name, i + 1u);

  for (b = 0; b < 3u; b++) {
    TshareFe basis[3];
    for (i = 0; i < 3u; i++) basis[i] = tshare_from_u64(i == b ? 1u : 0u);
    check(mpcfault_interp(&w4[b], xs, basis, 3, 4) == MPC_OK, row_name, b);
    check(mpcfault_interp(&w5[b], xs, basis, 3, 5) == MPC_OK, row_name, b);
  }
  for (b = 0; b < 3u; b++) y0[b] = shares[b * count];
  check(mpcfault_interp(&d4, xs, y0, 3, 4) == MPC_OK && tshare_eq(d4, shares[3u * count]), row_name, 0);
  check(mpcfault_interp(&d5, xs, y0, 3, 5) == MPC_OK && tshare_eq(d5, shares[4u * count]), row_name, 0);
  for (j = 0; j < count; j++) {
    TshareFe p4 = tshare_from_u64(0), p5 = tshare_from_u64(0);
    for (b = 0; b < 3u; b++) {
      TshareFe s_bj = shares[b * count + j];
      p4 = tshare_add(p4, tshare_mul(w4[b], s_bj));
      p5 = tshare_add(p5, tshare_mul(w5[b], s_bj));
    }
    if (!tshare_eq(p4, shares[3u * count + j]) || !tshare_eq(p5, shares[4u * count + j]))
      check(0, row_name, (unsigned)j);
  }
}

/* Per-phase signed digest rounds for an epoch: 4 private-share rounds (rounds
 * 3..6) with full degree-t checks, then 1 public-output round (round 7) over
 * KSK, BSK, pk, cast KSK, and all squash BSK row digests. */
static void au_key_digests(const MpcRoster *r, MpcBcastParty bp[TSHARE_PARTIES], MpcBus *bus,
                           const TkeygenShares *sh, const TfheKeys *kk, const TfhePke *pk, const SquashBsk *sb,
                           uint8_t h_chain[SHA512_BYTES]) {
  uint8_t ksk_d[SHA512_BYTES], bsk_d[SHA512_BYTES], pk_d[SHA512_BYTES], cksk_d[SHA512_BYTES], sq_d[SHA512_BYTES];
  uint8_t row_d[SHA512_BYTES], vals[TSHARE_PARTIES][SHA512_BYTES], hdr[4 + MPC_SESSION_BYTES + 8 + 4];
  Sha512 st, sq_st;
  size_t row, n_rows = (size_t)TFHE_LWE_N * SQUASH_GGSW_ROWS;
  unsigned i;

  au_share_row(r, bp, bus, 3, 0, &sh->lwe[0][0], TFHE_LWE_N, h_chain, "auth share deg-t lwe");
  au_share_row(r, bp, bus, 4, 1, &sh->glwe[0][0], TFHE_POLY_N, h_chain, "auth share deg-t glwe");
  au_share_row(r, bp, bus, 5, 2, &sh->pke[0][0], TFHE_BIG_N, h_chain, "auth share deg-t pke");
  au_share_row(r, bp, bus, 6, 3, &sh->squash[0][0], SQUASH_BIG_N, h_chain, "auth share deg-t squash");

  sha512_init(&st);
  hash_u64_le(&st, kk->ksk, TFHE_KSK_WORDS);
  sha512_final(&st, ksk_d);

  sha512_init(&st);
  hash_u64_le(&st, kk->bsk, TFHE_BSK_WORDS);
  sha512_final(&st, bsk_d);

  sha512_init(&st);
  hash_u64_le(&st, pk->pk_a, TFHE_POLY_N);
  hash_u64_le(&st, pk->pk_b, TFHE_POLY_N);
  sha512_final(&st, pk_d);

  sha512_init(&st);
  hash_u64_le(&st, pk->cksk, TFHE_KSK_WORDS);
  sha512_final(&st, cksk_d);

  sha512_init(&sq_st);
  for (row = 0; row < n_rows; row++) {
    sha512_init(&st);
    hash_sq128_le(&st, sb->ggsw + row * SQUASH_GLWE_WORDS, SQUASH_GLWE_WORDS);
    sha512_final(&st, row_d);
    sha512_update(&sq_st, row_d, SHA512_BYTES);
  }
  sha512_final(&sq_st, sq_d);

  memcpy(hdr, "CHPK", 4);
  memcpy(hdr + 4, r->session_id, MPC_SESSION_BYTES);
  put_le64(hdr + 36, r->epoch);
  put_le32(hdr + 44, 7u);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    sha512_init(&st);
    sha512_update(&st, hdr, sizeof hdr);
    sha512_update(&st, ksk_d, SHA512_BYTES);
    sha512_update(&st, bsk_d, SHA512_BYTES);
    sha512_update(&st, pk_d, SHA512_BYTES);
    sha512_update(&st, cksk_d, SHA512_BYTES);
    sha512_update(&st, sq_d, SHA512_BYTES);
    sha512_final(&st, vals[i]);
  }
  au_val_round(r, bp, bus, 7, vals, 1, h_chain, "auth public output digest");
}

/* Builds fault sets E = {}, E = {2} (self-verifying equivocation proof),
 * E = {2, 4} (complaint + missing defense), and E = {2, 4, 5} (complaint + bad
 * defense -> MPC_ERR_QUORUM) on a copy of the epoch 1 committee at H_PREV. */
static void au_fault_sets(MpcFaultSet *fs0, MpcFaultSet *fs1, MpcFaultSet *fs2, MpcFaultSet *fs3,
                          const MpcRoster *r, const MpcPartyNet src_net[TSHARE_PARTIES],
                          const MpcBcastParty src_bp[TSHARE_PARTIES], const uint8_t h_prev[SHA512_BYTES],
                          TfheDrbg *fdrbg) {
  static MpcPartyNet f_net[TSHARE_PARTIES];
  static MpcBcastParty f_bp[TSHARE_PARTIES];
  static MpcBus f_bus;
  static MpcFaultDeal deal4, deal5;
  static const uint8_t va[5] = {'e', 'q', '2', '-', 'A'}, vb[5] = {'e', 'q', '2', '-', 'B'};
  MpcPartyNet *ptrs[TSHARE_PARTIES];
  MpcMsg msg, msg_a, msg_b, comp, bad_def;
  uint8_t cbody[MPC_FAULT_COMPLAINT_BODY_BYTES], dbody[MPC_FAULT_DEFENSE_BODY_BYTES], bad_open[MPC_FAULT_OPENING_BYTES];
  unsigned i;
  int sent;

  memcpy(f_net, src_net, sizeof f_net);
  memcpy(f_bp, src_bp, sizeof f_bp);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    f_bp[i].net = &f_net[i];
    ptrs[i] = &f_net[i];
  }
  mpcbus_init(&f_bus, ptrs);

  mpcfault_set_init(fs0);
  *fs1 = *fs0;

  /* E = {2}: party 2 equivocates in broadcast round 9 (vA to P1,P3; vB to P4,P5). */
  for (i = 0; i < TSHARE_PARTIES; i++) mpcbcast_round_begin(&f_bp[i], 9, MPC_KIND_VAL);
  check(mpcbcast_send_val(&f_bp[1], &msg_a, 0, va, sizeof va) == MPC_OK, "fault eq2 send vA", 2);
  check(mpcbcast_send_val(&f_bp[1], &msg_b, 0, vb, sizeof vb) == MPC_OK, "fault eq2 send vB", 2);
  check(mpcbus_deliver(&f_bus, &msg_a, 1, MPC_ATTACK_NONE) == MPC_OK, "fault eq2 vA->1", 1);
  check(mpcbus_deliver(&f_bus, &msg_a, 3, MPC_ATTACK_NONE) == MPC_OK, "fault eq2 vA->3", 3);
  check(mpcbus_deliver(&f_bus, &msg_b, 4, MPC_ATTACK_NONE) == MPC_OK, "fault eq2 vB->4", 4);
  check(mpcbus_deliver(&f_bus, &msg_b, 5, MPC_ATTACK_NONE) == MPC_OK, "fault eq2 vB->5", 5);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (i == 1u) continue;
    check(mpcbcast_step_val(&f_bp[i]) == 0, "fault eq2 step_val", i + 1u);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (i == 1u) continue;
    check(mpcbcast_send_relay(&f_bp[i], &msg, 2, 0, &sent) == MPC_OK && sent == 1, "fault eq2 echo", i + 1u);
    check(mpcbus_post(&f_bus, &msg) == MPC_OK, "fault eq2 echo post", i + 1u);
  }
  check(mpcbus_flush(&f_bus) == 0, "fault eq2 echo flush", 9);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (i == 1u) continue;
    check(mpcbcast_step_relay(&f_bp[i], 2) == 0, "fault eq2 step echo", i + 1u);
    check(mpcbcast_send_relay(&f_bp[i], &msg, 3, 0, &sent) == MPC_OK, "fault eq2 ds3", i + 1u);
    if (sent) check(mpcbus_post(&f_bus, &msg) == MPC_OK, "fault eq2 ds3 post", i + 1u);
  }
  check(mpcbus_flush(&f_bus) == 0, "fault eq2 ds3 flush", 9);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (i == 1u) continue;
    check(mpcbcast_step_relay(&f_bp[i], 3) == 0, "fault eq2 step ds3", i + 1u);
    mpcbcast_finalize_round(&f_bp[i]);
    check(mpcbcast_send_digest(&f_bp[i], &msg) == MPC_OK, "fault eq2 send dig", i + 1u);
    check(mpcbus_post(&f_bus, &msg) == MPC_OK, "fault eq2 post dig", i + 1u);
  }
  check(mpcbus_flush(&f_bus) == 0, "fault eq2 dig flush", 9);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    if (i == 1u) continue;
    check(mpcbcast_step_digest(&f_bp[i]) == 0 && f_bp[i].has_cert, "fault eq2 cert", i + 1u);
    check(mpcbcast_cert_verify(r, &f_bp[i].cert, h_prev) == MPC_OK, "fault eq2 cert_verify", i + 1u);
    check(f_bp[i].slot[1].status == MPC_SLOT_BOT_EQUIV && f_bp[i].slot[1].has_evidence, "fault eq2 evidence", i + 1u);
  }
  check(mpcbcast_evidence_verify(r, &f_bp[0].slot[1].evidence) == MPC_OK, "fault eq2 ev verify", 2);
  check(mpcfault_evidence_exclude(fs1, r, &f_bp[0].slot[1].evidence) == MPC_OK, "fault eq2 exclude", 2);
  check(fs1->mask == (1u << 1) && fs1->reason[1] == MPC_FAULT_EQUIVOCATION, "fault eq2 mask", fs1->mask);

  /* E = {2, 4}: party 4 excluded via signed complaint + missing defense. */
  *fs2 = *fs1;
  check(mpcfault_deal_slot(&deal4, r, 9, 4, MPC_FAULT_SLOT_R, tshare_random(fdrbg), TSHARE_THRESHOLD, fdrbg) == MPC_OK,
        "fault p4 deal", 4);
  check(mpcfault_send_complaint(&f_net[0], &comp, cbody, 10, 9, 4, MPC_FAULT_SLOT_R) == MPC_OK, "fault p4 comp", 4);
  check(mpcbus_deliver(&f_bus, &comp, 3, MPC_ATTACK_NONE) == MPC_OK, "fault p4 comp deliver", 4);
  check(f_net[2].inbox_count > 0 &&
            mpcfault_judge(fs2, r, deal4.commit, 9, 4, &f_net[2].inbox[f_net[2].inbox_count - 1], NULL, NULL) ==
                MPC_ERR_DEFENSE,
        "fault p4 judge no defense", 4);
  check(fs2->mask == ((1u << 1) | (1u << 3)) && fs2->reason[3] == MPC_FAULT_NO_DEFENSE, "fault p4 mask", fs2->mask);

  /* E = {2, 4, 5}: party 5 excluded via signed complaint + bad defense -> quorum abort. */
  *fs3 = *fs2;
  check(mpcfault_deal_slot(&deal5, r, 9, 5, MPC_FAULT_SLOT_R, tshare_random(fdrbg), TSHARE_THRESHOLD, fdrbg) == MPC_OK,
        "fault p5 deal", 5);
  check(mpcfault_send_complaint(&f_net[0], &comp, cbody, 11, 9, 5, MPC_FAULT_SLOT_R) == MPC_OK, "fault p5 comp", 5);
  memcpy(bad_open, deal5.opening[MPC_FAULT_SLOT_R][0], MPC_FAULT_OPENING_BYTES);
  bad_open[0] ^= 1u;
  check(mpcfault_send_defense(&f_net[4], &bad_def, dbody, 11, 9, 1, MPC_FAULT_SLOT_R,
                              deal5.share[MPC_FAULT_SLOT_R][0], bad_open) == MPC_OK,
        "fault p5 bad def", 5);
  check(mpcfault_judge(fs3, r, deal5.commit, 9, 5, &comp, &bad_def, NULL) == MPC_ERR_DEFENSE, "fault p5 judge bad def", 5);
  check(fs3->mask == ((1u << 1) | (1u << 3) | (1u << 4)) && fs3->reason[4] == MPC_FAULT_BAD_DEFENSE, "fault p5 mask",
        fs3->mask);
  check(mpcfault_quorum(fs3, TSHARE_THRESHOLD) == MPC_ERR_QUORUM, "fault quorum abort |E|=3",
        mpcfault_excluded_count(fs3));
}

/* 1-round masked share recovery of excluded party K's degree-t share. */
static void au_recover_share(TshareFe *out, const TshareFe shares[TSHARE_PARTIES], const MpcRoster *r,
                             uint32_t mask_round, const MpcFaultSet *fs, unsigned k, TfheDrbg *drbg) {
  static MpcFaultDeal mdeal[TSHARE_PARTIES];
  static uint8_t agreed_commit[TSHARE_PARTIES][TSHARE_PARTIES][SHA512_BYTES];
  TshareFe u[TSHARE_PARTIES], masked[TSHARE_PARTIES];
  unsigned j, p;
  for (j = 0; j < TSHARE_PARTIES; j++) {
    if (mpcfault_is_excluded(fs, j + 1u)) continue;
    check(mpcfault_deal_mask(&mdeal[j], r, mask_round, j + 1u, drbg) == MPC_OK, "recover deal_mask", j + 1u);
    for (p = 0; p < TSHARE_PARTIES; p++) {
      u[p] = mpcfault_mask_point(p + 1u, k, mdeal[j].share[MPC_FAULT_SLOT_MASK][p]);
      memcpy(agreed_commit[j][p], mdeal[j].commit[MPC_FAULT_SLOT_MASK][p], SHA512_BYTES);
    }
    check(mpcfault_mask_check(u, k) == MPC_OK, "recover mask_check", k);
  }
  check(mpcfault_mask_combine(masked, shares, mdeal, agreed_commit, r, mask_round, fs, k) == MPC_OK,
        "recover mask_combine", k);
  check(mpcfault_recover_point(out, masked, fs, k) == MPC_OK, "recover point", k);
  check(tshare_eq(*out, shares[k - 1]), "recover point exact", k);
}

/* Representative degree-2t opening (squash GGSW bit I0, level 2, row r = 0 < K)
 * under E = {}, E = {2}, and E = {2, 4} via masked recovery, asserting
 * bit-identical outputs to the 0-cheater opening and MPC_ERR_QUORUM at |E|=3. */
static void au_squash_recovery(const MpcRoster *r, const TkeygenShares *sh, const SquashBsk *sb, size_t i0,
                               const SquashKey *clear_sk, SquashFftWork *sw, const MpcFaultSet *fs0,
                               const MpcFaultSet *fs1, const MpcFaultSet *fs2, const MpcFaultSet *fs3,
                               TfheDrbg *fdrbg) {
  enum { REP_COEFFS = 4 };
  static TshareNtt ntt;
  static TshareFe a_ntt[SQUASH_GLWE_K][TSHARE_N], s_ntt[TSHARE_N], lin[TSHARE_PARTIES][TSHARE_N];
  static Squash128 rep_ct[SQUASH_GLWE_WORDS], ph_rep[SQUASH_POLY_N];
  static MpcFaultDeal deal_z[TSHARE_PARTIES];
  const Squash128 *row_ct = sb->ggsw + i0 * SQUASH_GGSW_WORDS + (size_t)(SQUASH_GLWE_K + 1) * SQUASH_GLWE_WORDS;
  const MpcFaultSet *sets[3];
  const Squash128 g2_sq = squash_shl(squash_from_u64(1), 80);
  TshareFe g2_fe = tshare_from_u64(0), nil = tshare_from_u64(0);
  Squash128 e_sq[REP_COEFFS];
  unsigned i, j, k_dim, c, sc;
  size_t idx;

  sets[0] = fs0;
  sets[1] = fs1;
  sets[2] = fs2;
  g2_fe.w[1] = (uint64_t)1 << 16; /* 2^80 */
  tshare_ntt_init(&ntt);
  memset(rep_ct, 0, sizeof rep_ct);
  memcpy(rep_ct, row_ct, (size_t)SQUASH_GLWE_K * SQUASH_POLY_N * sizeof rep_ct[0]);
  for (k_dim = 0; k_dim < SQUASH_GLWE_K; k_dim++) {
    for (idx = 0; idx < SQUASH_POLY_N; idx++) {
      Squash128 a = row_ct[k_dim * SQUASH_POLY_N + idx];
      a_ntt[k_dim][idx] = tshare_from_u64(a.lo);
      a_ntt[k_dim][idx].w[1] = a.hi;
    }
    tshare_ntt_forward(&ntt, a_ntt[k_dim]);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    for (idx = 0; idx < SQUASH_POLY_N; idx++) lin[i][idx] = nil;
    for (k_dim = 0; k_dim < SQUASH_GLWE_K; k_dim++) {
      memcpy(s_ntt, &sh->squash[i][k_dim * SQUASH_POLY_N], sizeof s_ntt);
      tshare_ntt_forward(&ntt, s_ntt);
      for (idx = 0; idx < SQUASH_POLY_N; idx++)
        lin[i][idx] = tshare_add(lin[i][idx], tshare_mul(a_ntt[k_dim][idx], s_ntt[idx]));
    }
    tshare_ntt_inverse(&ntt, lin[i]);
  }

  for (c = 0; c < REP_COEFFS; c++) {
    uint64_t e_u64 = tfhe_tuniform(fdrbg, SQUASH_NOISE - 1u);
    TshareFe e_fe = tkeygen_lift(e_u64);
    TshareFe e_sh[TSHARE_PARTIES], lin_e[TSHARE_PARTIES], bit_sh[TSHARE_PARTIES], sq_sh[TSHARE_PARTIES];
    TshareFe w[TSHARE_PARTIES], open_fe0 = nil, open_fe;
    Squash128 open_w0 = squash_from_u64(0), open_w;
    uint32_t deal_round = 20u + c * 10u;

    e_sq[c] = squash_from_i64((int64_t)e_u64);
    tshare_share(e_sh, &e_fe, 1, fdrbg);
    for (i = 0; i < TSHARE_PARTIES; i++) {
      lin_e[i] = tshare_add(lin[i][c], e_sh[i]);
      bit_sh[i] = sh->lwe[i][i0];
      sq_sh[i] = sh->squash[i][c]; /* row r = 0 < K */
      check(mpcfault_deal_slot(&deal_z[i], r, deal_round, i + 1u, MPC_FAULT_SLOT_Z, nil, 2u * TSHARE_THRESHOLD,
                               fdrbg) == MPC_OK,
            "squash2t deal_z", c);
    }

    for (sc = 0; sc < 3u; sc++) {
      const MpcFaultSet *fs = sets[sc];
      for (i = 0; i < TSHARE_PARTIES; i++) {
        TshareFe bit_v, sq_v, lin_v, z_v;
        if (!mpcfault_is_excluded(fs, i + 1u)) {
          bit_v = bit_sh[i];
          sq_v = sq_sh[i];
          lin_v = lin_e[i];
          z_v = nil;
          for (j = 0; j < TSHARE_PARTIES; j++)
            if (!mpcfault_is_excluded(fs, j + 1u))
              z_v = tshare_add(z_v, deal_z[j].share[MPC_FAULT_SLOT_Z][i]);
        } else {
          TshareFe z_dealer[TSHARE_PARTIES];
          uint8_t z_open[TSHARE_PARTIES][MPC_FAULT_OPENING_BYTES], z_commit[TSHARE_PARTIES][SHA512_BYTES];
          uint32_t mr = deal_round + 1u + sc * 3u;
          au_recover_share(&bit_v, bit_sh, r, mr, fs, i + 1u, fdrbg);
          au_recover_share(&sq_v, sq_sh, r, mr + 1u, fs, i + 1u, fdrbg);
          au_recover_share(&lin_v, lin_e, r, mr + 2u, fs, i + 1u, fdrbg);
          for (j = 0; j < TSHARE_PARTIES; j++) {
            z_dealer[j] = deal_z[j].share[MPC_FAULT_SLOT_Z][i];
            memcpy(z_open[j], deal_z[j].opening[MPC_FAULT_SLOT_Z][i], MPC_FAULT_OPENING_BYTES);
            memcpy(z_commit[j], deal_z[j].commit[MPC_FAULT_SLOT_Z][i], SHA512_BYTES);
          }
          check(mpcfault_recover_dealer_sum(&z_v, i + 1u, MPC_FAULT_SLOT_Z, z_dealer, z_open, z_commit, r, deal_round,
                                            fs) == MPC_OK,
                "squash2t recover_z", c);
        }
        w[i] = tshare_add(tshare_sub(lin_v, tshare_mul(g2_fe, tshare_mul(bit_v, sq_v))), z_v);
      }
      check(mpcfault_open_2t(&open_fe, w, fs) == MPC_OK, "squash2t open_2t", c);
      open_w = tkeygen_word128(open_fe);
      if (sc == 0u) {
        open_fe0 = open_fe;
        open_w0 = open_w;
        rep_ct[SQUASH_GLWE_K * SQUASH_POLY_N + c] = open_w0;
      } else {
        check(tshare_eq(open_fe, open_fe0) && squash_eq(open_w, open_w0), "squash2t fault matches 0-cheater",
              c * 10u + sc);
      }
    }
    check(mpcfault_open_2t(&open_fe, w, fs3) == MPC_ERR_QUORUM, "squash2t quorum abort", c);
  }

  squash_glwe_phase(&f, sw, ph_rep, rep_ct, clear_sk);
  for (c = 0; c < REP_COEFFS; c++) {
    Squash128 got = ph_rep[c];
    if (clear.lwe_key[i0] != 0 && clear_sk->s[0][c] != 0) got = squash_add(got, g2_sq);
    check(squash_eq(got, e_sq[c]), "squash2t clear phase exact", c);
  }
}

int main(void) {
  static uint64_t lut[TFHE_POLY_N], ct[TFHE_BIG_N + 1], out[TFHE_BIG_N + 1], small[TFHE_LWE_N + 1];
  static uint64_t pbs[TFHE_BIG_N + 1], bits[SQUASH_BIG_N], mask[TFHE_POLY_N], body[TFHE_PLAIN];
  static Squash128 sq[SQUASH_BIG_N + 1], ph[SQUASH_POLY_N], sqm[4][SQUASH_BIG_N + 1];
  static const unsigned all[TSHARE_PARTIES] = {1, 2, 3, 4, 5}, subset[2][3] = {{1, 3, 5}, {2, 4, 5}};
  static TshareFe all_partial[4][TSHARE_PARTIES], fnoise[3 * TSHARE_PARTIES];
  TshareFe partial[TSHARE_PARTIES];
  Squash128 tph, tph_sub0[4];
  static uint8_t table[TFHE_PLAIN], msg[TFHE_PLAIN], seed[TFHE_SEED_BYTES], joint[SHA512_BYTES];
  uint8_t h_chain[SHA512_BYTES], td_vals[TSHARE_PARTIES][SHA512_BYTES], re_vals[TSHARE_PARTIES][SHA512_BYTES];
  MpcFaultSet fs0, fs1, fs2, fs3;
  SquashPbsWork *pw = malloc(sizeof *pw);
  SquashFftWork *sw = malloc(sizeof *sw);
  TfheDrbg party[TSHARE_PARTIES], masks, d, fdrbg, party_next[TSHARE_PARTIES], masks_next;
  TshareFe lambda[TSHARE_PARTIES];
  SquashBsk bsk, bsk_next;
  uint64_t zero = 0;
  clock_t c0;
  double reenc_time, auth_time = 0.0;
  unsigned i, m, bad;
  size_t j, i0 = TFHE_LWE_N;
  int ok = 1;
  if (pw == NULL || sw == NULL) {
    free(pw);
    free(sw);
    puts("FAIL mpc work allocation");
    return 1;
  }
  tfhe_fft_init(&f);
  memset(party, 0, sizeof party);
  memset(party_next, 0, sizeof party_next);
  memcpy(seed, "charter-lang S6b U4b mpc party 1", 32);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    seed[31] = (uint8_t)('1' + i);
    tfhe_drbg_init(&party[i], seed);
  }
  c0 = clock();
  au_committee(&au_roster, au_net, &au_bus, au_bp, 1, 0x51);
  ok = au_toss(&au_roster, au_bp, &au_bus, joint, &masks, party, h_chain);
  auth_time += since(c0);
  tkeygen_shares(&s, party);
  c0 = clock();
  if (!ok || !tkeygen_keys(&k, &p, &bsk, &s, &f, &masks, party)) {
    puts("FAIL mpc coin toss or keys");
    return 1;
  }
  printf("mpc keys: tkeygen_keys %.1f s\n", since(c0));
  c0 = clock();
  au_key_digests(&au_roster, au_bp, &au_bus, &s, &k, &p, &bsk, h_chain);
  printf("mpc auth e1 digests: %.2f s\n", since(c0));

  /* The secret key fields stay 0; the clear keys come from all 5 parties. */
  for (j = 0; j < TFHE_LWE_N; j++) zero |= k.lwe_key[j];
  for (j = 0; j < TFHE_POLY_N; j++) zero |= k.glwe_key[j];
  for (j = 0; j < TFHE_BIG_N; j++) zero |= p.key[j];
  check(zero == 0, "secret key fields are 0", 0);
  check(tshare_lagrange(lambda, all, TSHARE_PARTIES), "lagrange", 0);
  clear = k;
  pc = p;
  bad = open_key(clear.lwe_key, &s.lwe[0][0], TFHE_LWE_N, lambda);
  bad += open_key(clear.glwe_key, &s.glwe[0][0], TFHE_POLY_N, lambda);
  bad += open_key(pc.key, &s.pke[0][0], TFHE_BIG_N, lambda);
  bad += open_key(bits, &s.squash[0][0], SQUASH_BIG_N, lambda);
  for (j = 0; j < SQUASH_BIG_N; j++) sk.s[j / SQUASH_POLY_N][j % SQUASH_POLY_N] = (int64_t)bits[j];
  tfhe_fft_forward(&f, &clear.glwe_key_fourier, clear.glwe_key);
  check(bad == 0, "clear keys, bad bits", bad);
  for (i = 0; i < TFHE_PLAIN; i++) table[i] = (uint8_t)i;
  tfhe_lut(lut, table);
  tfhe_drbg_init(&d, (const uint8_t *)"charter-lang S6b U4b mpc tests!!");

  /* The MPC KSK: m under the big key, then the key switch to the small key. */
  c0 = clock();
  for (m = 0; m < TFHE_PLAIN; m++) {
    tfhe_lwe_encrypt(ct, clear.glwe_key, TFHE_BIG_N, tfhe_encode(m), TFHE_GLWE_NOISE, &d);
    tfhe_keyswitch(small, ct, k.ksk);
    check(tfhe_decode(tfhe_lwe_phase(small, clear.lwe_key, TFHE_LWE_N)) == m, "key switch of m", m);
  }
  printf("mpc ksk rows: %.2f s\n", since(c0));

  /* The MPC KSK and BSK: one PBS of the identity LUT per m. */
  c0 = clock();
  for (m = 0; m < TFHE_PLAIN; m++) {
    tfhe_lwe_encrypt(ct, clear.glwe_key, TFHE_BIG_N, tfhe_encode(m), TFHE_GLWE_NOISE, &d);
    tfhe_pbs(&f, pbs, ct, &clear, lut);
    check(tfhe_decode(tfhe_lwe_phase(pbs, clear.glwe_key, TFHE_BIG_N)) == m, "pbs of m", m);
  }
  printf("mpc pbs rows: %.2f s\n", since(c0));

  /* The MPC pk: one chunk of the 16 messages 15 to 0, then the MPC cast KSK. */
  c0 = clock();
  for (m = 0; m < TFHE_PLAIN; m++) msg[m] = (uint8_t)(TFHE_PLAIN - 1u - m);
  tfhe_pke_encrypt(mask, body, &p, msg, TFHE_PLAIN, &d);
  for (m = 0; m < TFHE_PLAIN; m++) {
    tfhe_pke_expand(ct, mask, body[m], m);
    check(tfhe_decode(tfhe_lwe_phase(ct, pc.key, TFHE_BIG_N)) == msg[m], "pk encryption of entry", m);
    tfhe_pke_cast(&f, out, ct, &p, &clear);
    check(tfhe_decode(tfhe_lwe_phase(out, clear.glwe_key, TFHE_BIG_N)) == msg[m], "cast of entry", m);
  }
  printf("mpc pk and cast rows: %.2f s\n", since(c0));

  /* The S5 chain under the MPC keys (Q-S6-18 (a)). */
  c0 = clock();
  chain_rows(&d);
  printf("mpc chain rows: %.2f s, %u PBS\n", since(c0), chain_pbs);

  /* The MPC squash BSK: the squash PBS of an S5 PBS output of m. */
  c0 = clock();
  for (m = 0; m < TFHE_PLAIN; m += 5) {
    tfhe_lwe_encrypt(ct, clear.glwe_key, TFHE_BIG_N, tfhe_encode(m), TFHE_GLWE_NOISE, &d);
    tfhe_pbs(&f, pbs, ct, &clear, lut);
    squash_pbs(&f, pw, sq, pbs, k.ksk, &bsk);
    check(tdec_decode(phase(sq, &sk)) == m, "squash pbs of m", m);
    memcpy(sqm[m / 5u], sq, sizeof sq);
  }
  printf("mpc squash pbs rows: %.2f s\n", since(c0));

  /* Threshold decryption (Q-C7) of the squash PBS outputs of m = 0, 5, 10, 15
   * with the MPC squash key shares, by the subsets {1, 3, 5} and {2, 4, 5},
   * plus S8b U5 fault sets E = {}, {2}, {2, 4} and quorum abort E = {2, 4, 5}. */
  c0 = clock();
  for (m = 0; m < 4u; m++) {
    TfheDrbg d_sub0 = d;
    for (i = 0; i < 2u; i++) {
      check(tdec_run(&tph, partial, &s.squash[0][0], sqm[m], sqm[m][SQUASH_BIG_N], subset[i], 3, &d) &&
                tdec_decode(tph) == 5u * m,
            "tdec of m", 5u * m);
      if (i == 0u) tph_sub0[m] = tph;
    }
    for (i = 0; i < 3u; i++) tdec_flood(fnoise + i * TSHARE_PARTIES, &d_sub0);
    for (i = 0; i < TSHARE_PARTIES; i++)
      check(tdec_partial(&all_partial[m][i], &s.squash[i][0], sqm[m], fnoise, 3, i + 1u) == 1, "auth tdec partial",
            m * 10u + i + 1u);
  }
  for (i = 0; i < TSHARE_PARTIES; i++) {
    Sha512 st;
    uint8_t hdr[4 + MPC_SESSION_BYTES + 8 + 4 + 1], fe[TSHARE_BYTES];
    sha512_init(&st);
    memcpy(hdr, "CHTD", 4);
    memcpy(hdr + 4, au_roster.session_id, MPC_SESSION_BYTES);
    put_le64(hdr + 36, au_roster.epoch);
    put_le32(hdr + 44, 8u);
    hdr[48] = (uint8_t)(i + 1u);
    sha512_update(&st, hdr, sizeof hdr);
    for (m = 0; m < 4u; m++) {
      tshare_bytes(fe, all_partial[m][i]);
      sha512_update(&st, fe, sizeof fe);
    }
    sha512_final(&st, td_vals[i]);
  }
  au_val_round(&au_roster, au_bp, &au_bus, 8, td_vals, 0, h_chain, "auth tdec partials");
  tfhe_drbg_init(&fdrbg, (const uint8_t *)"charter-lang S8b U5 fault drbg!!");
  au_fault_sets(&fs0, &fs1, &fs2, &fs3, &au_roster, au_net, au_bp, h_chain, &fdrbg);
  for (m = 0; m < 4u; m++) {
    TshareFe v0, v1, v2, v3, p_cor[TSHARE_PARTIES];
    Squash128 ph0, ph1, ph2, body_m = sqm[m][SQUASH_BIG_N];
    check(mpcfault_open_t(&v0, all_partial[m], &fs0) == MPC_OK, "auth tdec open E={}", m);
    ph0 = squash_sub(body_m, tkeygen_word128(v0));
    check(tdec_decode(ph0) == 5u * m && squash_eq(ph0, tph_sub0[m]), "auth tdec phase E={}", 5u * m);

    memcpy(p_cor, all_partial[m], sizeof p_cor);
    p_cor[1] = tshare_add(p_cor[1], tshare_from_u64(1));
    check(mpcfault_open_t(&v1, p_cor, &fs1) == MPC_OK, "auth tdec open E={2}", m);
    ph1 = squash_sub(body_m, tkeygen_word128(v1));
    check(tshare_eq(v1, v0) && squash_eq(ph1, ph0) && tdec_decode(ph1) == 5u * m, "auth tdec phase E={2}", 5u * m);

    p_cor[3] = tshare_add(p_cor[3], tshare_from_u64(1));
    check(mpcfault_open_t(&v2, p_cor, &fs2) == MPC_OK, "auth tdec open E={2,4}", m);
    ph2 = squash_sub(body_m, tkeygen_word128(v2));
    check(tshare_eq(v2, v0) && squash_eq(ph2, ph0) && tdec_decode(ph2) == 5u * m, "auth tdec phase E={2,4}", 5u * m);

    check(mpcfault_open_t(&v3, all_partial[m], &fs3) == MPC_ERR_QUORUM, "auth tdec quorum E={2,4,5}", m);
  }
  printf("mpc tdec rows: %.2f s\n", since(c0));

  /* The MPC squash BSK, the GGSW of the first LWE key bit 1 (I0): level 2,
   * row 0 (level 2 starts at row K + 1) has the phase e - g_2 S_0 under the
   * squash key (g_2 = 2^80), with |e| <= 5 2^29 (the sum of 5 party noises). */
  c0 = clock();
  for (j = TFHE_LWE_N; j > 0; j--)
    if (clear.lwe_key[j - 1] == 1) i0 = j - 1;
  check(i0 < TFHE_LWE_N, "squash ggsw, no lwe key bit 1", 0);
  if (i0 < TFHE_LWE_N) {
    const Squash128 g2 = squash_shl(squash_from_u64(1), 80), b = squash_from_u64((uint64_t)5 << 29);
    squash_glwe_phase(&f, sw, ph, bsk.ggsw + i0 * SQUASH_GGSW_WORDS + (size_t)(SQUASH_GLWE_K + 1) * SQUASH_GLWE_WORDS, &sk);
    for (j = 0; j < SQUASH_POLY_N; j++) {
      /* v + b in [0, 2 b] is v in [-b, b]. */
      Squash128 v = squash_add(ph[j], b);
      if (sk.s[0][j] != 0) v = squash_add(v, g2);
      check(v.hi == 0 && v.lo <= 2u * b.lo, "squash ggsw level 2 row 0 coefficient", (unsigned)j);
    }
  }
  printf("mpc squash ggsw row: %.2f s\n", since(c0));
  if (i0 < TFHE_LWE_N) {
    c0 = clock();
    au_squash_recovery(&au_roster, &s, &bsk, i0, &sk, sw, &fs0, &fs1, &fs2, &fs3, &fdrbg);
    printf("mpc auth squash2t recovery: %.2f s\n", since(c0));
  }

  /* S6b U5: the masked re-encryption from epoch e to epoch e+1. The masks and
   * the commitments come before the e+1 keygen, and the e squash BSK goes
   * before it (peak about 1.2 GB). The e+1 key set: new party seeds, a new
   * coin toss, tkeygen_shares and tkeygen_keys. */
  c0 = clock();
  for (i = 0; i < TFHE_PLAIN; i++) table[i] = (uint8_t)(i % TFHE_MSG_MOD);
  tfhe_lut(reenc_lut, table);
  reenc_masks(party);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    Sha512 st;
    uint8_t hdr[4 + MPC_SESSION_BYTES + 8 + 4 + 1];
    sha512_init(&st);
    memcpy(hdr, "CHRE", 4);
    memcpy(hdr + 4, au_roster.session_id, MPC_SESSION_BYTES);
    put_le64(hdr + 36, au_roster.epoch);
    put_le32(hdr + 44, 9u);
    hdr[48] = (uint8_t)(i + 1u);
    sha512_update(&st, hdr, sizeof hdr);
    sha512_update(&st, &reenc_commit[i][0][0], (size_t)REENC_BLOCKS * SHA512_BYTES);
    sha512_final(&st, re_vals[i]);
  }
  au_val_round(&au_roster, au_bp, &au_bus, 9, re_vals, 0, h_chain, "auth reenc commits");
  reenc_rows_e(pw, &bsk, subset, party, &d);
  reenc_time = since(c0);
  squash_bsk_release(&bsk);
  memcpy(seed, "charter-lang S6b U5 epoch2 pty 1", 32);
  for (i = 0; i < TSHARE_PARTIES; i++) {
    seed[31] = (uint8_t)('1' + i);
    tfhe_drbg_init(&party_next[i], seed);
  }
  c0 = clock();
  au_committee(&au_roster, au_net, &au_bus, au_bp, 2, 0x52);
  ok = au_toss(&au_roster, au_bp, &au_bus, joint, &masks_next, party_next, h_chain);
  auth_time += since(c0);
  tkeygen_shares(&s_next, party_next);
  c0 = clock();
  if (!ok || !tkeygen_keys(&k_next, &p_next, &bsk_next, &s_next, &f, &masks_next, party_next)) {
    puts("FAIL mpc e+1 coin toss or keys");
    return 1;
  }
  printf("mpc keys e+1: tkeygen_keys %.1f s\n", since(c0));
  c0 = clock();
  au_key_digests(&au_roster, au_bp, &au_bus, &s_next, &k_next, &p_next, &bsk_next, h_chain);
  printf("mpc auth e2 digests: %.2f s (toss total %.2f s)\n", since(c0), auth_time);
  c0 = clock();
  reenc_rows_next(pw, &p_next, &k_next, &bsk_next, &s_next.squash[0][0], subset, party, &d);
  printf("mpc reenc rows: %.2f s\n", reenc_time + since(c0));
  if (fails == 0) puts("mpc key set rows: passed");
  squash_bsk_release(&bsk_next);
  tfhe_pke_release(&p_next);
  tfhe_keys_release(&k_next);
  tfhe_pke_release(&p);
  tfhe_keys_release(&k);
  free(pw);
  free(sw);
  return fails != 0;
}
