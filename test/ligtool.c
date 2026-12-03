/* S7 L1 and L2: the rows of the Ligero back end (fr, ntt, merkle, then the
 * prover and the verifier of lig.c). build/ligtool runs all rows; it exits 1
 * when a row fails. `ligtool prove NAME FILE` writes the proof of the circuit
 * NAME (smoke or gbits) to FILE, and `ligtool verify NAME FILE` checks it: the
 * exit code is 0 when the proof verifies, 1 when it does not, 2 for a bad
 * call. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "front/ed25519.h"
#include "front/fhe.h"
#include "front/fr.h"
#include "front/lig.h"
#include "front/merkle.h"
#include "front/ntt.h"
#include "front/poseidon2.h"
#include "front/sha512.h"
#include "front/tfhe.h"
#include "front/zk.h"

#include "wasm_kernel.h"
#include "wkframe.h"

#include "nodetr.h"

static int failed;

static void row(int ok, const char *name) {
  if (!ok) {
    printf("FAIL ligtool: %s\n", name);
    failed = 1;
  }
}

static int fr_eq(const ZkFr *a, const ZkFr *b) { return memcmp(a->limb, b->limb, sizeof a->limb) == 0; }

static int fr_is(const ZkFr *a, uint64_t v) {
  const ZkFr b = zk_fr_u64(v);
  return fr_eq(a, &b);
}

/* r - 1 as an Fr element (0 - 1 mod r). */
static ZkFr fr_minus_one(void) {
  const ZkFr zero = zk_fr_u64(0), one = zk_fr_u64(1);
  return zk_fr_sub(&zero, &one);
}

static void exp_u64(uint64_t v, uint32_t e[ZK_LIMBS]) {
  memset(e, 0, ZK_LIMBS * sizeof *e);
  e[0] = (uint32_t)v;
  e[1] = (uint32_t)(v >> 32);
}

/* X^(2^K) by K squarings. */
static ZkFr fr_sq_n(ZkFr x, unsigned k) {
  unsigned i;
  for (i = 0; i < k; i++) x = zk_fr_mul(&x, &x);
  return x;
}

/* ---- 128-bit integers for the primality proofs (no __int128: tcc). ---- */

typedef struct U128 {
  uint64_t hi, lo;
} U128;

static U128 u128(uint64_t hi, uint64_t lo) {
  U128 x;
  x.hi = hi;
  x.lo = lo;
  return x;
}

static int u128_cmp(U128 a, U128 b) {
  if (a.hi != b.hi) return a.hi < b.hi ? -1 : 1;
  if (a.lo != b.lo) return a.lo < b.lo ? -1 : 1;
  return 0;
}

static U128 u128_add(U128 a, U128 b) {
  U128 s;
  s.lo = a.lo + b.lo;
  s.hi = a.hi + b.hi + (s.lo < a.lo ? 1u : 0u);
  return s;
}

static U128 u128_sub(U128 a, U128 b) {
  U128 d;
  d.lo = a.lo - b.lo;
  d.hi = a.hi - b.hi - (a.lo < b.lo ? 1u : 0u);
  return d;
}

static U128 u128_shr1(U128 a) { return u128(a.hi >> 1, (a.lo >> 1) | (a.hi << 63)); }

static int u128_bit(U128 a, unsigned i) { return (int)((i < 64 ? a.lo >> i : a.hi >> (i - 64)) & 1u); }

/* A B for 64-bit A and B, by 32-bit halves. */
static U128 mul64(uint64_t a, uint64_t b) {
  const uint64_t al = a & 0xffffffffu, ah = a >> 32, bl = b & 0xffffffffu, bh = b >> 32;
  const uint64_t ll = al * bl, lh = al * bh, hl = ah * bl, hh = ah * bh;
  const uint64_t mid = (ll >> 32) + (lh & 0xffffffffu) + (hl & 0xffffffffu);
  return u128(hh + (lh >> 32) + (hl >> 32) + (mid >> 32), (mid << 32) | (ll & 0xffffffffu));
}

/* A + B mod N and A B mod N for A, B < N < 2^127 (double and add). */
static U128 addmod(U128 a, U128 b, U128 n) {
  const U128 s = u128_add(a, b);
  return u128_cmp(s, n) >= 0 ? u128_sub(s, n) : s;
}

static U128 mulmod(U128 a, U128 b, U128 n) {
  U128 acc = u128(0, 0);
  unsigned i;
  for (i = 128; i > 0; i--) {
    acc = addmod(acc, acc, n);
    if (u128_bit(b, i - 1)) acc = addmod(acc, a, n);
  }
  return acc;
}

static U128 powmod(U128 a, U128 e, U128 n) {
  U128 acc = u128(0, 1);
  unsigned i;
  for (i = 128; i > 0; i--) {
    acc = mulmod(acc, acc, n);
    if (u128_bit(e, i - 1)) acc = mulmod(acc, a, n);
  }
  return acc;
}

/* gcd(X, N) for an odd N and 0 < X < N (binary). */
static U128 gcd_odd(U128 x, U128 n) {
  U128 a = x, b = n;
  while (!u128_bit(a, 0)) a = u128_shr1(a);
  while (u128_cmp(a, b) != 0) {
    if (u128_cmp(a, b) > 0) {
      a = u128_sub(a, b);
      while (!u128_bit(a, 0)) a = u128_shr1(a);
    } else {
      b = u128_sub(b, a);
      while (!u128_bit(b, 0)) b = u128_shr1(b);
    }
  }
  return a;
}

/* 1 when N (below 2^64) is prime: strong probable prime to the 12 prime bases
 * 2 .. 37, a proof below 318665857834031151167461 (about 2^78; Sorenson and
 * Webster, Math. Comp. 86 (2017) 985-1003). */
static int prime_mr(U128 n) {
  static const unsigned base[12] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
  const U128 one = u128(0, 1);
  U128 d, nm1;
  unsigned s = 0, i, j;
  int ok = 1;
  if (n.hi != 0 || n.lo < 2) return 0;
  for (i = 0; i < 12; i++)
    if (n.lo == base[i]) return 1;
  for (i = 0; i < 12; i++)
    if (n.lo % base[i] == 0) return 0;
  nm1 = u128_sub(n, one);
  for (d = nm1; !u128_bit(d, 0); d = u128_shr1(d)) s++;
  for (i = 0; ok && i < 12; i++) {
    U128 x = powmod(u128(0, base[i]), d, n);
    int pass = u128_cmp(x, one) == 0 || u128_cmp(x, nm1) == 0;
    for (j = 1; !pass && j < s; j++) {
      x = mulmod(x, x, n);
      pass = u128_cmp(x, nm1) == 0;
    }
    ok = pass;
  }
  return ok;
}

/* The prime factors of r - 1 with their powers. Q (94 bits) is proved by
 * Pocklington (fr_rows); the others by prime_mr. */
static const struct {
  U128 q;
  unsigned power;
} FACTOR[] = {
  {{0, 2u}, 28},
  {{0, 3u}, 2},
  {{0, 13u}, 1},
  {{0, 29u}, 1},
  {{0, 983u}, 1},
  {{0, 11003u}, 1},
  {{0, 237073u}, 1},
  {{0, 405928799u}, 1},
  {{0, 1670836401704629u}, 1},
  {{0x2ca6487cu, 0xfcd795e8729527e1u}, 1} /* 13818364434197438864469338081 */
};
enum { FACTORS = sizeof FACTOR / sizeof FACTOR[0] };

/* ACC = ACC F for 8 limbs of 32 bits; 0 on a carry past 256 bits. */
static int big_mul(uint32_t acc[ZK_LIMBS], U128 f) {
  const uint32_t fl[4] = {(uint32_t)f.lo, (uint32_t)(f.lo >> 32), (uint32_t)f.hi, (uint32_t)(f.hi >> 32)};
  uint32_t t[ZK_LIMBS + 4];
  unsigned i, j;
  int ok = 1;
  memset(t, 0, sizeof t);
  for (i = 0; i < ZK_LIMBS; i++) {
    uint64_t carry = 0;
    for (j = 0; j < 4; j++) {
      const uint64_t s = (uint64_t)t[i + j] + (uint64_t)acc[i] * fl[j] + carry;
      t[i + j] = (uint32_t)s;
      carry = s >> 32;
    }
    t[i + 4] = (uint32_t)carry;
  }
  for (i = ZK_LIMBS; i < ZK_LIMBS + 4; i++) ok = ok && t[i] == 0;
  memcpy(acc, t, ZK_LIMBS * sizeof *acc);
  return ok;
}

/* The product of the factors, with the power of factor SKIP one less
 * (SKIP = FACTORS: all). 0 on overflow. */
static int cofactor(unsigned skip, uint32_t e[ZK_LIMBS]) {
  unsigned i, k;
  int ok = 1;
  exp_u64(1, e);
  for (i = 0; i < FACTORS; i++)
    for (k = 0; k < FACTOR[i].power - (i == skip ? 1u : 0u); k++) ok = ok && big_mul(e, FACTOR[i].q);
  return ok;
}

/* 1 when G^((r - 1) / q) != 1 for each prime q of r - 1. */
static int generates(uint64_t g) {
  const ZkFr gg = zk_fr_u64(g);
  uint32_t e[ZK_LIMBS];
  unsigned i;
  int ok = 1;
  for (i = 0; i < FACTORS; i++) {
    ZkFr x;
    ok = ok && cofactor(i, e);
    x = zk_fr_pow(&gg, e);
    ok = ok && !fr_is(&x, 1);
  }
  return ok;
}

static void fr_rows(void) {
  const ZkFr m1 = fr_minus_one(), zero = zk_fr_u64(0);
  /* 5^((r - 1) / 2^28), from Python 3 pow at RESUME31 (an independent value). */
  static const uint32_t W28[ZK_LIMBS] = {0x725b19f0u, 0x9bd61b6eu, 0x41112ed4u, 0x402d111eu,
                                         0x8ef62abcu, 0x00e0a7ebu, 0xa58a7e85u, 0x2a3c09f0u};
  const U128 Q = FACTOR[FACTORS - 1].q, F = u128(0, 0xea007c3431338fu), C = u128(0, 0x30d8d2ea20u);
  ZkFr sample[7], x, y, w;
  uint32_t e[ZK_LIMBS], e2[ZK_LIMBS];
  unsigned i, log;
  int ok;

  /* The factors: each prime, the product r - 1. */
  for (i = 0, ok = 1; i + 1 < FACTORS; i++) ok = ok && prime_mr(FACTOR[i].q);
  row(ok, "fr factors below 2^64 prime (Miller-Rabin, bases 2 .. 37)");
  /* Pocklington for Q: Q - 1 = F C, F prime, F^2 > Q, 2^(Q-1) = 1, gcd(2^C - 1, Q) = 1. */
  x = zk_fr_u64(0);
  row(prime_mr(F), "fr Pocklington F prime");
  row(u128_cmp(mul64(F.lo, C.lo), u128_sub(Q, u128(0, 1))) == 0, "fr Pocklington Q - 1 = F C");
  row(u128_cmp(mul64(F.lo, F.lo), Q) > 0, "fr Pocklington F^2 > Q");
  row(u128_cmp(powmod(u128(0, 2), u128_sub(Q, u128(0, 1)), Q), u128(0, 1)) == 0, "fr Pocklington 2^(Q-1) = 1");
  {
    const U128 a = powmod(u128(0, 2), C, Q);
    row(a.hi != 0 || a.lo > 1, "fr Pocklington 2^C not 0 or 1");
    row((a.hi != 0 || a.lo > 1) && u128_cmp(gcd_odd(u128_sub(a, u128(0, 1)), Q), u128(0, 1)) == 0,
        "fr Pocklington gcd(2^C - 1, Q) = 1");
  }
  ok = cofactor(FACTORS, e);
  y = zk_fr_u64(0);
  memcpy(y.limb, e, sizeof y.limb);
  row(ok && fr_eq(&y, &m1), "fr product of the factors = r - 1");

  /* The generator: 5 (the pinned one) and 7 both generate. */
  row(generates(ZK_FR_GENERATOR), "fr 5 generates the units mod r");
  row(generates(7), "fr 7 generates the units mod r");
  row(!generates(4), "fr 4 (a square) does not generate");

  /* pow and inv. */
  sample[0] = zk_fr_u64(1);
  sample[1] = zk_fr_u64(2);
  sample[2] = zk_fr_u64(5);
  sample[3] = zk_fr_u64(0x123456789abcdefu);
  sample[4] = m1;
  zk_fr_root(28, &sample[5]);
  sample[6] = zk_fr_sub(&m1, &sample[3]);
  for (i = 0, ok = 1; i < 7; i++) {
    ZkFr inv, t;
    ok = ok && zk_fr_inv(&sample[i], &inv);
    t = zk_fr_mul(&sample[i], &inv);
    ok = ok && fr_is(&t, 1);
    memcpy(e, m1.limb, sizeof e);
    t = zk_fr_pow(&sample[i], e);
    ok = ok && fr_is(&t, 1);
    exp_u64(0, e);
    t = zk_fr_pow(&sample[i], e);
    ok = ok && fr_is(&t, 1);
    exp_u64(1, e);
    t = zk_fr_pow(&sample[i], e);
    ok = ok && fr_eq(&t, &sample[i]);
    exp_u64(3, e);
    t = zk_fr_pow(&sample[i], e);
    x = zk_fr_mul(&sample[i], &sample[i]);
    x = zk_fr_mul(&x, &sample[i]);
    ok = ok && fr_eq(&t, &x);
    /* a^12345 a^67890 = a^80235 */
    exp_u64(12345, e);
    exp_u64(67890, e2);
    t = zk_fr_pow(&sample[i], e);
    x = zk_fr_pow(&sample[i], e2);
    t = zk_fr_mul(&t, &x);
    exp_u64(80235, e);
    x = zk_fr_pow(&sample[i], e);
    ok = ok && fr_eq(&t, &x);
  }
  row(ok, "fr pow and inv on 7 samples (a a^-1 = 1, a^(r-1) = 1, a^0, a^1, a^3, a^(e1+e2))");
  row(!zk_fr_inv(&zero, &x), "fr inv(0) refused");
  for (i = 0, x = zero; i < ZK_LIMBS; i++) x.limb[i] = 0xffffffffu;
  row(!zk_fr_inv(&x, &y), "fr inv(non-canonical) refused");

  /* The roots of unity. */
  ok = zk_fr_root(28, &w);
  row(ok && memcmp(w.limb, W28, sizeof W28) == 0, "fr root 2^28 = 5^((r-1)/2^28) (the Python value)");
  for (log = 0, ok = 1; log <= ZK_FR_TWO_ADICITY; log++) {
    ok = ok && zk_fr_root(log, &x);
    y = fr_sq_n(x, log);
    ok = ok && fr_is(&y, 1);
    if (log > 0) {
      y = fr_sq_n(x, log - 1);
      ok = ok && fr_eq(&y, &m1);
    }
  }
  row(ok, "fr root 2^k has order exactly 2^k for k = 0 .. 28");
  row(!zk_fr_root(29, &x), "fr root 2^29 refused");
  x = zk_fr_u64(ZK_FR_GENERATOR);
  x = fr_sq_n(x, ZK_FR_TWO_ADICITY);
  row(!fr_is(&x, 1), "fr 5 is outside the 2^28 subgroup (the coset shift)");
  if (!failed) printf("fr rows: passed\n");
}

/* ---- ntt rows ---- */

/* splitmix64: the fixed samples of the ntt and merkle rows. */
static uint64_t mix_state = 0x2545f4914f6cdd1du;

static uint64_t mix64(void) {
  uint64_t z = (mix_state += 0x9e3779b97f4a7c15u);
  z = (z ^ (z >> 30)) * 0xbf58476d1ce4e5b9u;
  z = (z ^ (z >> 27)) * 0x94d049bb133111ebu;
  return z ^ (z >> 31);
}

/* A sample over all of Fr: ((a 2^64 + b) 2^64 + c) 2^64 + d mod r. */
static ZkFr fr_sample(void) {
  const ZkFr two32 = zk_fr_u64((uint64_t)1 << 32);
  const ZkFr two64 = zk_fr_mul(&two32, &two32);
  ZkFr x = zk_fr_u64(mix64());
  unsigned i;
  for (i = 0; i < 3; i++) {
    const ZkFr d = zk_fr_u64(mix64());
    x = zk_fr_mul(&x, &two64);
    x = zk_fr_add(&x, &d);
  }
  return x;
}

/* C(X) by Horner: TERMS coefficients, low degree first. */
static ZkFr horner(const ZkFr *c, uint32_t terms, const ZkFr *x) {
  ZkFr y = zk_fr_u64(0);
  uint32_t i;
  for (i = terms; i > 0; i--) {
    y = zk_fr_mul(&y, x);
    y = zk_fr_add(&y, &c[i - 1]);
  }
  return y;
}

/* 1 when A_j = C(S w^j) for each j < 2^LOG, w = zk_fr_root(LOG): the naive
 * O(n^2) evaluation. */
static int naive_agrees(const ZkFr *a, const ZkFr *c, uint32_t terms, unsigned log, const ZkFr *s) {
  ZkFr w, x = *s;
  uint32_t j;
  int ok = zk_fr_root(log, &w);
  for (j = 0; j < (uint32_t)1 << log; j++) {
    const ZkFr y = horner(c, terms, &x);
    ok = ok && fr_eq(&a[j], &y);
    x = zk_fr_mul(&x, &w);
  }
  return ok;
}

static void ntt_rows(void) {
  enum { NAIVE = 6, TRIP = 12, H_LOG = 3, L_LOG = 5 };
  static ZkFr c[1 << TRIP], a[1 << TRIP], keep[1 << TRIP];
  static const uint32_t SPOT[] = {0, 1, 2047, 4095};
  const ZkFr one = zk_fr_u64(1), zero = zk_fr_u64(0), g = zk_fr_u64(ZK_NTT_SHIFT);
  const uint32_t big = (uint32_t)1 << TRIP, hn = (uint32_t)1 << H_LOG, ln = (uint32_t)1 << L_LOG;
  uint32_t n, j, e[ZK_LIMBS];
  unsigned log;
  int fwd = 1, inv = 1, cfwd = 1, cinv = 1, ok;
  ZkFr w, x, y;

  for (log = 0; log <= NAIVE; log++) {
    n = (uint32_t)1 << log;
    for (j = 0; j < n; j++) c[j] = fr_sample();
    memcpy(a, c, n * sizeof *a);
    ok = zk_ntt(a, log);
    fwd = fwd && ok && naive_agrees(a, c, n, log, &one);
    ok = zk_intt(a, log);
    inv = inv && ok && memcmp(a, c, n * sizeof *a) == 0;
    memcpy(a, c, n * sizeof *a);
    ok = zk_coset_ntt(a, log);
    cfwd = cfwd && ok && naive_agrees(a, c, n, log, &g);
    ok = zk_coset_intt(a, log);
    cinv = cinv && ok && memcmp(a, c, n * sizeof *a) == 0;
  }
  row(fwd, "ntt on 2^a points = the naive evaluation at w^j (a = 0 .. 6)");
  row(inv, "ntt intt(ntt(c)) = c (a = 0 .. 6)");
  row(cfwd, "ntt coset on 2^a points = the naive evaluation at 5 w^j (a = 0 .. 6)");
  row(cinv, "ntt coset_intt(coset_ntt(c)) = c (a = 0 .. 6)");

  /* 2^12: four naive points, then the round trips. */
  for (j = 0; j < big; j++) c[j] = fr_sample();
  memcpy(a, c, sizeof a);
  ok = zk_ntt(a, TRIP) && zk_fr_root(TRIP, &w);
  for (j = 0; j < sizeof SPOT / sizeof *SPOT; j++) {
    exp_u64(SPOT[j], e);
    x = zk_fr_pow(&w, e);
    y = horner(c, big, &x);
    ok = ok && fr_eq(&a[SPOT[j]], &y);
  }
  row(ok, "ntt at 2^12 = the naive evaluation at w^0, w^1, w^2047, w^4095");
  ok = zk_intt(a, TRIP) && memcmp(a, c, sizeof a) == 0;
  ok = ok && zk_coset_ntt(a, TRIP) && memcmp(a, c, sizeof a) != 0;
  ok = ok && zk_coset_intt(a, TRIP) && memcmp(a, c, sizeof a) == 0;
  row(ok, "ntt round trips at 2^12 (plain and coset)");

  /* The low-degree extension of the prover: 2^3 values on H = <w_8>, their
   * interpolant (degree < 8), its values on the coset 5 <w_32>. */
  for (j = 0; j < hn; j++) c[j] = fr_sample();
  memcpy(a, c, hn * sizeof *a);
  ok = zk_intt(a, H_LOG) && naive_agrees(c, a, hn, H_LOG, &one);
  memcpy(keep, a, hn * sizeof *a);
  for (j = hn; j < ln; j++) a[j] = zero;
  ok = ok && zk_coset_ntt(a, L_LOG) && naive_agrees(a, keep, hn, L_LOG, &g);
  row(ok, "ntt low-degree extension: 2^3 values on H, their interpolant on the coset 5 <w_32>");

  memcpy(keep, a, ln * sizeof *a);
  ok = !zk_ntt(a, 29) && !zk_intt(a, 29) && !zk_coset_ntt(a, 29) && !zk_coset_intt(a, 29);
  row(ok && memcmp(a, keep, ln * sizeof *a) == 0, "ntt 2^29 refused, the entries not written");
  if (!failed) printf("ntt rows: passed\n");
}

/* ---- merkle rows ---- */

/* Known answers from hashlib (W/s7-u6-r32-merkle-kat.py, an independent
 * SHA-512): H(0 || 1 || 2), H(0), the node of the leaves of the columns (0)
 * and (1), and the root over the leaves of the columns (0) .. (3). An Fr
 * element is 32 bytes, low byte first. */
static const uint8_t KAT_LEAF12[32] = {0xc8, 0x8e, 0xff, 0xe4, 0x15, 0x98, 0x2e, 0x4e, 0x17, 0xb5, 0xcb,
                                       0xd3, 0x9f, 0xe5, 0xbd, 0x2a, 0xb8, 0x14, 0x5b, 0x9e, 0x1b, 0x25,
                                       0xfc, 0x49, 0x7e, 0x9e, 0x7d, 0x8b, 0xdc, 0x35, 0x6f, 0xbe};
static const uint8_t KAT_NODE01[32] = {0x31, 0xa1, 0xc5, 0x61, 0x72, 0x70, 0x96, 0xbc, 0x3e, 0xad, 0x13,
                                       0x36, 0xd5, 0x71, 0x91, 0x93, 0xa3, 0x68, 0x50, 0x77, 0x85, 0x07,
                                       0x52, 0x76, 0x0d, 0x3c, 0x43, 0xbf, 0x32, 0xa7, 0x2d, 0x05};
static const uint8_t KAT_ROOT4[32] = {0xc8, 0x0a, 0x75, 0x76, 0x7b, 0x34, 0x61, 0x82, 0xcd, 0x6c, 0x30,
                                      0xe6, 0x87, 0x8c, 0xbd, 0x67, 0x4a, 0xb3, 0xa7, 0xb4, 0xd7, 0x57,
                                      0xb3, 0xd9, 0x84, 0xc3, 0xe1, 0x2b, 0xb0, 0x17, 0x3c, 0x3b};
static const uint8_t KAT_EMPTY[32] = {0xb8, 0x24, 0x4d, 0x02, 0x89, 0x81, 0xd6, 0x93, 0xaf, 0x7b, 0x45,
                                      0x6a, 0xf8, 0xef, 0xa4, 0xca, 0xd6, 0x3d, 0x28, 0x2e, 0x19, 0xff,
                                      0x14, 0x94, 0x2c, 0x24, 0x6e, 0x50, 0xd9, 0x35, 0x1d, 0x22};

/* The 32 bytes of A, low byte first. */
static void fr_bytes(const ZkFr *a, uint8_t out[32]) {
  unsigned k;
  for (k = 0; k < 32; k++) out[k] = (uint8_t)(a->limb[k / 4] >> (8 * (k % 4)));
}

/* OUT = the leaf hashes of LEAF at the COUNT indices IDX. */
static void gather(const uint8_t *leaf, const uint32_t *idx, size_t count, uint8_t *out) {
  size_t i;
  for (i = 0; i < count; i++)
    memcpy(out + i * ZK_MERKLE_BYTES, leaf + (size_t)idx[i] * ZK_MERKLE_BYTES, ZK_MERKLE_BYTES);
}

static void merkle_rows(void) {
  enum { HB = ZK_MERKLE_BYTES, LOG = 4, N = 1 << LOG, BIG = 10, OPEN = 309, STRIDE = 389 };
  static uint8_t leaf[(1 << BIG) * HB], sib[OPEN * BIG * HB + HB], lv[OPEN * HB], mark[1 << BIG];
  static const uint32_t SET[] = {1, 2, 9, 15}, NEAR[] = {1, 2, 9, 14}, ONE[] = {5};
  static const uint32_t DESC[] = {2, 1}, DUP[] = {1, 1}, PAST[] = {N};
  uint32_t idx[OPEN], all[N], j;
  uint8_t h[HB], h2[HB], b0[HB], b1[HB], path[LOG * HB];
  const uint8_t *root;
  ZkFr col[2];
  ZkMerkle t;
  size_t hashes = 0, i, count;
  unsigned b;
  int ok, good, bad;

  /* The definition, against hashlib. */
  col[0] = zk_fr_u64(1);
  col[1] = zk_fr_u64(2);
  zk_merkle_leaf(col, 2, h);
  row(memcmp(h, KAT_LEAF12, HB) == 0, "merkle leaf of the column (1, 2) = H(0 || 1 || 2) (hashlib)");
  zk_merkle_leaf(col, 0, h);
  row(memcmp(h, KAT_EMPTY, HB) == 0, "merkle leaf of the empty column = H(0) (hashlib)");
  for (j = 0; j < 4; j++) {
    col[0] = zk_fr_u64(j);
    zk_merkle_leaf(col, 1, leaf + j * HB);
  }
  zk_merkle_node(leaf, leaf + HB, h);
  row(memcmp(h, KAT_NODE01, HB) == 0, "merkle node of the leaves (0) and (1) = H(1 || l0 || l1) (hashlib)");
  ok = zk_merkle_build(&t, 2, leaf) == ZK_OK && memcmp(zk_merkle_root(&t), KAT_ROOT4, HB) == 0;
  zk_merkle_free(&t);
  row(ok, "merkle root over the leaves (0) .. (3) (hashlib)");
  col[0] = fr_sample();
  col[1] = fr_sample();
  fr_bytes(&col[0], b0);
  fr_bytes(&col[1], b1);
  zk_merkle_leaf(col, 2, h);
  zk_merkle_node(b0, b1, h2);
  row(memcmp(h, h2, HB) != 0, "merkle the leaf tag and the node tag give different hashes of the same 64 bytes");
  row(zk_merkle_build(&t, ZK_MERKLE_LOG_MAX + 1, leaf) == ZK_ERR_COUNT && t.node == NULL,
      "merkle build over 2^29 leaves refused");

  /* A tree over 2^4 leaves: the paths. */
  for (j = 0; j < N; j++) {
    col[0] = fr_sample();
    col[1] = fr_sample();
    zk_merkle_leaf(col, 2, leaf + j * HB);
  }
  ok = zk_merkle_build(&t, LOG, leaf) == ZK_OK;
  row(ok, "merkle build over 2^4 leaves");
  if (!ok) return;
  root = zk_merkle_root(&t);
  for (j = 0, good = 1, bad = 1; j < N; j++) {
    const uint8_t *lj = leaf + j * HB;
    good = good && zk_merkle_path(&t, j, path) && zk_merkle_path_check(root, LOG, j, lj, path);
    memcpy(h, lj, HB);
    h[j % HB] ^= 1u;
    bad = bad && !zk_merkle_path_check(root, LOG, j, h, path);
    for (b = 0; b < LOG; b++) {
      path[b * HB + 7] ^= 0x80u;
      bad = bad && !zk_merkle_path_check(root, LOG, j, lj, path);
      path[b * HB + 7] ^= 0x80u;
    }
    bad = bad && !zk_merkle_path_check(root, LOG, j ^ 1u, lj, path);
  }
  row(good, "merkle the path of each of the 16 leaves verifies");
  row(bad, "merkle a path refuses a changed leaf, a changed sibling (each level) and the index j ^ 1");
  row(!zk_merkle_path(&t, N, path) && !zk_merkle_path_check(root, LOG, N, leaf, path) &&
          !zk_merkle_path_check(root, ZK_MERKLE_LOG_MAX + 1, 0, leaf, path),
      "merkle a path at index 2^4, a check at index 2^4 or at log 29 refused");

  /* The multi-open. Leaves 1, 2, 9, 15: 4 hashes at the leaf level, 2 at
   * level 1, 1 at level 2, 0 at level 3. */
  gather(leaf, SET, 4, lv);
  ok = zk_merkle_open(&t, SET, 4, sib, &hashes) == ZK_OK && hashes == 7 &&
       zk_merkle_check(root, LOG, SET, 4, lv, sib, hashes);
  row(ok, "merkle multi-open of the leaves 1, 2, 9, 15 of 16: 7 hashes, verifies");
  for (i = 0, bad = 1; i < 4; i++) {
    lv[i * HB + 3] ^= 1u;
    bad = bad && !zk_merkle_check(root, LOG, SET, 4, lv, sib, hashes);
    lv[i * HB + 3] ^= 1u;
  }
  for (i = 0; i < hashes; i++) {
    sib[i * HB + 11] ^= 1u;
    bad = bad && !zk_merkle_check(root, LOG, SET, 4, lv, sib, hashes);
    sib[i * HB + 11] ^= 1u;
  }
  bad = bad && !zk_merkle_check(root, LOG, SET, 4, lv, sib, hashes - 1);
  bad = bad && !zk_merkle_check(root, LOG, SET, 4, lv, sib, hashes + 1);
  bad = bad && !zk_merkle_check(root, LOG, NEAR, 4, lv, sib, hashes);
  row(bad, "merkle multi-open refuses a changed leaf, a changed hash (each), a missing hash, an extra hash and "
           "the indices 1, 2, 9, 14");
  ok = zk_merkle_open(&t, DESC, 2, sib, &hashes) == ZK_ERR_MAP && zk_merkle_open(&t, DUP, 2, sib, &hashes) == ZK_ERR_MAP &&
       zk_merkle_open(&t, PAST, 1, sib, &hashes) == ZK_ERR_MAP && zk_merkle_open(&t, SET, 0, sib, &hashes) == ZK_ERR_MAP;
  ok = ok && !zk_merkle_check(root, LOG, DESC, 2, lv, sib, 0) && !zk_merkle_check(root, LOG, DUP, 2, lv, sib, 0) &&
       !zk_merkle_check(root, LOG, PAST, 1, lv, sib, 0) && !zk_merkle_check(root, LOG, SET, 0, lv, sib, 0);
  row(ok, "merkle multi-open and check refuse a decreasing, a repeated, an out-of-range and an empty index set");
  ok = zk_merkle_open(&t, ONE, 1, sib, &hashes) == ZK_OK && hashes == LOG && zk_merkle_path(&t, ONE[0], path) &&
       memcmp(sib, path, LOG * HB) == 0;
  row(ok, "merkle multi-open of one leaf = its path");
  for (j = 0; j < N; j++) all[j] = j;
  ok = zk_merkle_open(&t, all, N, sib, &hashes) == ZK_OK && hashes == 0 && zk_merkle_check(root, LOG, all, N, leaf, sib, 0);
  row(ok, "merkle multi-open of all 16 leaves: 0 hashes, verifies");
  zk_merkle_free(&t);

  /* 309 of 2^10 leaves (the t of Q-L1): j 389 mod 2^10 for j < 309 (389 is
   * odd, so the indices are distinct), in increasing order. */
  for (i = 0; i < sizeof leaf; i++) leaf[i] = (uint8_t)mix64();
  for (j = 0; j < OPEN; j++) mark[(j * STRIDE) % (1u << BIG)] = 1;
  for (j = 0, count = 0; j < 1u << BIG; j++)
    if (mark[j]) idx[count++] = j;
  ok = count == OPEN && zk_merkle_build(&t, BIG, leaf) == ZK_OK;
  row(ok, "merkle build over 2^10 leaves, 309 distinct indices");
  if (!ok) return;
  root = zk_merkle_root(&t);
  gather(leaf, idx, count, lv);
  ok = zk_merkle_open(&t, idx, count, sib, &hashes) == ZK_OK && hashes > 0 && hashes < count * BIG &&
       zk_merkle_check(root, BIG, idx, count, lv, sib, hashes);
  lv[100 * HB] ^= 1u;
  ok = ok && !zk_merkle_check(root, BIG, idx, count, lv, sib, hashes);
  zk_merkle_free(&t);
  row(ok, "merkle multi-open of 309 of 2^10 leaves: fewer than 3090 hashes, verifies; a changed leaf refused");
  if (!failed) printf("merkle rows: passed (309 of 2^10 leaves: %zu hashes)\n", hashes);
}

/* ---- S7 L2: the prover and the verifier (lig.c). ---- */

enum {
  FIX_BITS = 64,
  ROW_TEXT = 200,
  P_ROOT = 16,    /* the proof byte offsets (lig.h): the root */
  P_Q = 48,       /* q0 */
  P_FR = 32       /* the bytes of one element */
};

/* One circuit with its witness. The witness points into the fixture, so a
 * fixture is not copied. */
typedef struct Fixture {
  ZkCircuit c;
  ZkFr input[2], weight[FIX_BITS], output[1];
  ZkMatrix matrix;
  uint32_t map;
  ZkWitness w;
  uint32_t mul; /* fix_dangling: the value of the mul */
} Fixture;

static void fix_wire(Fixture *f) {
  f->matrix.rows = 1;
  f->matrix.cols = f->c.weights;
  f->matrix.entry = f->weight;
  f->map = 0;
  f->w.inputs = f->c.inputs;
  f->w.input = f->input;
  f->w.matrices = 1;
  f->w.matrix = &f->matrix;
  f->w.maps = 1;
  f->w.map = &f->map;
  f->w.outputs = f->c.outputs;
  f->w.output = f->output;
}

/* The smoke circuit of zktool: x w = y for the inputs x, y and the weight w,
 * and the output 0 is the const 1. */
static void fix_smoke(Fixture *f, uint64_t x, uint64_t y, uint64_t w) {
  const ZkFr one = zk_fr_u64(1);
  uint32_t p, k;
  memset(f, 0, sizeof *f);
  zk_init(&f->c, 2, 1, 1);
  p = zk_mul(&f->c, zk_input(&f->c, 0), zk_weight(&f->c, 0));
  zk_eq(&f->c, p, zk_input(&f->c, 1));
  k = zk_const(&f->c, &one);
  (void)zk_out(&f->c, 0, k);
  f->input[0] = zk_fr_u64(x);
  f->input[1] = zk_fr_u64(y);
  f->weight[0] = zk_fr_u64(w);
  f->output[0] = one;
  fix_wire(f);
}

/* The gbits circuit of zktool: the 64 weights are the bits of the input x. */
static void fix_gbits(Fixture *f, uint64_t x) {
  memset(f, 0, sizeof *f);
  zk_init(&f->c, 1, FIX_BITS, 0);
  zk_bits(&f->c, zk_input(&f->c, 0), 0, FIX_BITS);
  f->input[0] = zk_fr_u64(x);
  zk_bits_fill(f->weight, &f->input[0], FIX_BITS);
  fix_wire(f);
}

/* One mul of the input 3 and the weight 5 that no eq uses: only the
 * quadratic test sees a wrong product. */
static void fix_dangling(Fixture *f) {
  memset(f, 0, sizeof *f);
  zk_init(&f->c, 1, 1, 0);
  f->mul = zk_mul(&f->c, zk_input(&f->c, 0), zk_weight(&f->c, 0));
  f->input[0] = zk_fr_u64(3);
  f->weight[0] = zk_fr_u64(5);
  fix_wire(f);
}

static LigErr fix_verify(const Fixture *f, const ZkFr *input, const ZkFr *output, const LigProof *p) {
  return lig_verify(&f->c, input, f->c.inputs, output, f->c.outputs, p->byte, p->count);
}

static LigErr own_verify(const Fixture *f, const LigProof *p) { return fix_verify(f, f->input, f->output, p); }

/* 1 when the proof P of F does not verify (the Merkle check: the public
 * values are in the seed of the open columns) for each public value plus 1. */
static int publics_bound(const Fixture *f, const LigProof *p) {
  const ZkFr one = zk_fr_u64(1);
  uint32_t i;
  int ok = 1;
  for (i = 0; i < f->c.inputs + f->c.outputs; i++) {
    ZkFr in[2], out[1], *t;
    memcpy(in, f->input, sizeof in);
    memcpy(out, f->output, sizeof out);
    t = i < f->c.inputs ? &in[i] : &out[i - f->c.inputs];
    *t = zk_fr_add(t, &one);
    ok = ok && fix_verify(f, in, out, p) == LIG_ERR_MERKLE;
  }
  return ok;
}

static void named_row(int ok, const char *name, const char *what) {
  char text[ROW_TEXT];
  snprintf(text, sizeof text, "lig %s %s", name, what);
  row(ok, text);
}

/* The two fixed seeds of the rows. A proof is a function of the seed, the
 * circuit, the public values and the witness, so a row gives the same bytes
 * on each run. The prove mode takes its seed from /dev/urandom. */
static const uint8_t SEED_A[LIG_SEED_BYTES] = {
    0x00, 0x01, 0x02, 0x03, 0x04, 0x05, 0x06, 0x07, 0x08, 0x09, 0x0a, 0x0b, 0x0c, 0x0d, 0x0e, 0x0f,
    0x10, 0x11, 0x12, 0x13, 0x14, 0x15, 0x16, 0x17, 0x18, 0x19, 0x1a, 0x1b, 0x1c, 0x1d, 0x1e, 0x1f};
static const uint8_t SEED_B[LIG_SEED_BYTES] = {
    0xf0, 0xe1, 0xd2, 0xc3, 0xb4, 0xa5, 0x96, 0x87, 0x78, 0x69, 0x5a, 0x4b, 0x3c, 0x2d, 0x1e, 0x0f,
    0xf1, 0xe2, 0xd3, 0xc4, 0xb5, 0xa6, 0x97, 0x88, 0x79, 0x6a, 0x5b, 0x4c, 0x3d, 0x2e, 0x1f, 0x00};

/* The 32-bit word (low byte first) at the byte AT of P. AT + 4 is not after
 * the end of P. */
static uint32_t proof_word(const LigProof *p, size_t at) {
  const uint8_t *b = p->byte + at;
  return (uint32_t)b[0] | (uint32_t)b[1] << 8 | (uint32_t)b[2] << 16 | (uint32_t)b[3] << 24;
}

/* The byte offset of the count of Merkle hashes in a proof of the sizes S. */
static size_t cnt_at(const LigParams *s) {
  return P_Q + (size_t)5 * s->k * P_FR + (size_t)LIG_COLUMNS * (s->rows + LIG_COL_EXTRA) * P_FR;
}

/* 1 when P has the L3 layout for the sizes S: version 2, and the count of
 * Merkle hashes at the L2 offset plus 39552 (LIG_COLUMNS x 4 elements: u0,
 * m1, m2 and the salt of each open column), with the proof size that the
 * count gives. The size is not a fixed number: the open columns, and with
 * them the hash count, change with the seed. */
static int layout_ok(const LigParams *s, const LigProof *p) {
  size_t l2 = P_Q + (size_t)5 * s->k * P_FR + (size_t)LIG_COLUMNS * s->rows * P_FR;
  size_t cnt = cnt_at(s);
  if (cnt != l2 + 39552 || p->count < cnt + 4 || proof_word(p, 0) != 2) return 0;
  return p->count == cnt + 4 + (size_t)proof_word(p, cnt) * ZK_MERKLE_BYTES;
}

/* 1 when the COUNT elements at the byte AT are not the same in P and in Q. */
static int part_differs(const LigProof *p, const LigProof *q, size_t at, size_t count) {
  size_t bytes = count * P_FR;
  return at + bytes <= p->count && at + bytes <= q->count && memcmp(p->byte + at, q->byte + at, bytes) != 0;
}

/* 1 when the prover refuses the false witness of BAD, and the forced proof
 * fails the linear sum. */
static int refused(const Fixture *bad) {
  LigProof p = {NULL, 0};
  int ok = lig_prove(&bad->c, &bad->w, SEED_A, &p) == LIG_ERR_UNSAT && p.byte == NULL && p.count == 0;
  ok = ok && lig_prove_forced(&bad->c, &bad->w, SEED_A, NULL, 0, &p) == LIG_OK && p.count > 0;
  ok = ok && own_verify(bad, &p) == LIG_ERR_LINEAR_SUM;
  lig_proof_free(&p);
  return ok;
}

/* The four case families: the true instance A, a second true instance B and
 * the false witness BAD for the public values of A; then the layout and the
 * seed rows of L3. *KEEP = the proof of A. */
static void family_rows(const char *name, const Fixture *a, const Fixture *b, const Fixture *bad, LigProof *keep) {
  LigProof pa = {NULL, 0}, pb = {NULL, 0}, again = {NULL, 0}, other = {NULL, 0};
  LigParams s;
  int va = lig_prove(&a->c, &a->w, SEED_A, &pa) == LIG_OK && pa.count > 0 && own_verify(a, &pa) == LIG_OK;
  int vb = lig_prove(&b->c, &b->w, SEED_A, &pb) == LIG_OK && pb.count > 0 && own_verify(b, &pb) == LIG_OK;
  int ok;
  named_row(va, name, "accepts: the proof of the true witness verifies");
  named_row(vb, name, "proves: the proof of a second instance verifies");
  named_row(refused(bad), name, "refuses: the prover refuses the false witness; the forced proof fails the linear sum");
  ok = pa.count > 0 && pb.count > 0 && own_verify(b, &pa) == LIG_ERR_MERKLE && own_verify(a, &pb) == LIG_ERR_MERKLE;
  named_row(ok && publics_bound(a, &pa), name, "instance_refused: a changed public value fails the verify");
  ok = va && vb && lig_params(&a->c, &s) == LIG_OK;
  named_row(ok && layout_ok(&s, &pa) && layout_ok(&s, &pb), name,
            "layout: version 2; the hash count is 39552 bytes after its L2 place and gives the proof size");
  named_row(ok && lig_prove(&a->c, &a->w, SEED_A, &again) == LIG_OK && again.count == pa.count &&
                memcmp(again.byte, pa.byte, pa.count) == 0,
            name, "seed: one seed gives the same proof bytes two times");
  named_row(ok && lig_prove(&a->c, &a->w, SEED_B, &other) == LIG_OK && own_verify(a, &other) == LIG_OK &&
                part_differs(&pa, &other, P_ROOT, 1) && part_differs(&pa, &other, P_Q, s.k) &&
                part_differs(&pa, &other, P_Q + (size_t)s.k * P_FR, (size_t)2 * s.k) &&
                part_differs(&pa, &other, P_Q + (size_t)3 * s.k * P_FR, (size_t)2 * s.k),
            name, "seed: a second seed gives another root, q0, q1 and q2 for the same witness; the proof verifies");
  named_row(ok && part_differs(&pa, &pb, P_Q, s.k), name,
            "seed: one seed with a second witness gives another q0; the two proofs verify");
  lig_proof_free(&again);
  lig_proof_free(&other);
  lig_proof_free(&pb);
  *keep = pa;
}

/* The verify result for the proof P of F with bit 0 of the byte AT changed. */
static LigErr flip(const Fixture *f, const LigProof *p, size_t at) {
  LigErr e;
  if (at >= p->count) return LIG_OK;
  p->byte[at] ^= 1u;
  e = own_verify(f, p);
  p->byte[at] ^= 1u;
  return e;
}

/* The verify result with the element at the byte AT set to 2^256 - 1. */
static LigErr not_canonical(const Fixture *f, const LigProof *p, size_t at) {
  uint8_t keep[P_FR];
  LigErr e;
  if (at + P_FR > p->count) return LIG_OK;
  memcpy(keep, p->byte + at, P_FR);
  memset(p->byte + at, 0xff, P_FR);
  e = own_verify(f, p);
  memcpy(p->byte + at, keep, P_FR);
  return e;
}

/* The changed proof bytes of the true proof P of F: each site with the error
 * of the check that finds it. */
static void tamper_rows(const Fixture *f, const LigProof *p) {
  LigParams s;
  size_t col, cnt, mask;
  uint8_t *big;
  if (lig_params(&f->c, &s) != LIG_OK || p->count == 0) {
    row(0, "lig tamper: the true proof is there");
    return;
  }
  col = P_Q + (size_t)5 * s.k * P_FR;
  cnt = col + (size_t)LIG_COLUMNS * (s.rows + LIG_COL_EXTRA) * P_FR;
  mask = col + (size_t)s.rows * P_FR; /* u0, m1, m2 and the salt of the first open column */
  row(p->count > cnt + 4 + ZK_MERKLE_BYTES, "lig tamper: the proof has the columns and one Merkle hash at least");
  row(flip(f, p, P_ROOT) == LIG_ERR_MERKLE, "lig tamper: a changed root fails the Merkle check");
  row(flip(f, p, P_Q) == LIG_ERR_MERKLE, "lig tamper: a changed q0 gives other open columns");
  row(flip(f, p, P_Q + (size_t)s.k * P_FR) == LIG_ERR_MERKLE, "lig tamper: a changed q1 gives other open columns");
  row(flip(f, p, P_Q + (size_t)3 * s.k * P_FR) == LIG_ERR_MERKLE, "lig tamper: a changed q2 gives other open columns");
  row(flip(f, p, col) == LIG_ERR_MERKLE, "lig tamper: a changed open column value fails the Merkle check");
  row(flip(f, p, mask) == LIG_ERR_MERKLE, "lig tamper: a changed u0 value of an open column fails the Merkle check");
  row(flip(f, p, mask + P_FR) == LIG_ERR_MERKLE,
      "lig tamper: a changed m1 value of an open column fails the Merkle check");
  row(flip(f, p, mask + 2 * P_FR) == LIG_ERR_MERKLE,
      "lig tamper: a changed m2 value of an open column fails the Merkle check");
  row(flip(f, p, mask + 3 * P_FR) == LIG_ERR_MERKLE,
      "lig tamper: a changed salt of an open column fails the Merkle check");
  row(flip(f, p, cnt - P_FR) == LIG_ERR_MERKLE,
      "lig tamper: a changed salt of the last open column fails the Merkle check");
  row(flip(f, p, p->count - 1) == LIG_ERR_MERKLE, "lig tamper: a changed last Merkle hash fails the Merkle check");
  row(flip(f, p, cnt + 4) == LIG_ERR_MERKLE, "lig tamper: a changed Merkle hash fails the Merkle check");
  row(flip(f, p, 0) == LIG_ERR_FORMAT, "lig tamper: a changed version word is a format error");
  row(flip(f, p, 4) == LIG_ERR_FORMAT, "lig tamper: a changed log k word is a format error");
  row(flip(f, p, 8) == LIG_ERR_FORMAT, "lig tamper: a changed rows word is a format error");
  row(flip(f, p, 12) == LIG_ERR_FORMAT, "lig tamper: a changed columns word is a format error");
  row(flip(f, p, cnt) == LIG_ERR_FORMAT, "lig tamper: a changed hash count is a format error");
  row(not_canonical(f, p, P_Q) == LIG_ERR_FORMAT, "lig tamper: a q0 element that is not canonical is a format error");
  row(not_canonical(f, p, col) == LIG_ERR_FORMAT, "lig tamper: a column element that is not canonical is a format error");
  row(not_canonical(f, p, mask) == LIG_ERR_FORMAT, "lig tamper: a mask value that is not canonical is a format error");
  row(not_canonical(f, p, mask + 3 * P_FR) == LIG_ERR_FORMAT,
      "lig tamper: a salt that is not canonical is a format error");
  row(lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, p->byte, p->count - 1) == LIG_ERR_FORMAT,
      "lig tamper: a proof without its last byte is a format error");
  row(lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, p->byte, cnt) == LIG_ERR_FORMAT,
      "lig tamper: a proof cut before the hash count is a format error");
  big = calloc(p->count + 1, 1);
  if (big != NULL) memcpy(big, p->byte, p->count);
  row(big != NULL &&
          lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, big, p->count + 1) == LIG_ERR_FORMAT,
      "lig tamper: a proof with one more byte is a format error");
  free(big);
}

/* The calls that the prover and the verifier refuse before the tests. */
static void refusal_rows(const Fixture *f, const LigProof *p) {
  ZkFr big = zk_fr_u64(0), in[sizeof f->input / sizeof f->input[0]];
  ZkWitness w = f->w;
  ZkCircuit c;
  LigParams s;
  LigProof q = {NULL, 0};
  uint64_t far;
  int ok = lig_params(&f->c, &s) == LIG_OK;
  row(ok && s.log_k == 9 && s.k == 512 && s.l == 203 && s.n == 2048 && s.muls == 1 && s.vrows == 1 && s.trows == 1 &&
          s.rows == 4,
      "lig params of smoke: k 512, l 203, n 2048, one v row and one row for each of x, y, z");
  row(ok && cnt_at(&s) == 161072, "lig layout of smoke: the hash count is at byte 161072 (the L2 byte 121520 + 39552)");
  row(lig_verify(&f->c, f->input, f->c.inputs - 1, f->output, f->c.outputs, p->byte, p->count) == LIG_ERR_INSTANCE,
      "lig verify: a wrong input count is an instance error");
  row(lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs + 1, p->byte, p->count) == LIG_ERR_INSTANCE,
      "lig verify: a wrong output count is an instance error");
  memset(big.limb, 0xff, sizeof big.limb);
  row(lig_verify(&f->c, f->input, f->c.inputs, &big, f->c.outputs, p->byte, p->count) == LIG_ERR_INSTANCE,
      "lig verify: a public value that is not canonical is an instance error");
  memcpy(in, f->input, sizeof in);
  in[0] = big;
  row(lig_verify(&f->c, in, f->c.inputs, f->output, f->c.outputs, p->byte, p->count) == LIG_ERR_INSTANCE,
      "lig verify: an input of 2^256 - 1 is an instance error");
  far = (uint64_t)s.rows * s.l;
  row(ok && lig_prove_forced(&f->c, &f->w, SEED_A, &far, 1, &q) == LIG_ERR_WITNESS && q.byte == NULL && q.count == 0,
      "lig prove: a tweak position after the last row is a witness error");
  w.inputs = f->c.inputs - 1;
  row(lig_prove(&f->c, &w, SEED_A, &q) == LIG_ERR_WITNESS && q.byte == NULL,
      "lig prove: a witness with a wrong input count is a witness error");
  zk_init(&c, 1, 1, 0);
  zk_refuse(&c);
  row(lig_params(&c, &s) == LIG_ERR_REFUSED && lig_prove(&c, &f->w, SEED_A, &q) == LIG_ERR_REFUSED && q.byte == NULL &&
          lig_verify(&c, f->input, 1, f->output, 0, p->byte, p->count) == LIG_ERR_REFUSED,
      "lig refused circuit: the sizes, the prover and the verifier give the refused error");
  zk_free(&c);
}

/* The mul that no eq uses: the product is wrong in z and in v (the linear
 * rows hold), then in z only. */
static void dangling_rows(void) {
  Fixture d;
  LigParams s;
  LigProof p = {NULL, 0};
  uint64_t tw[2] = {0, 0};
  int ok;
  fix_dangling(&d);
  ok = lig_params(&d.c, &s) == LIG_OK;
  tw[0] = lig_at_z(&s, 0);
  tw[1] = lig_at_value(&s, d.mul);
  row(ok && lig_prove(&d.c, &d.w, SEED_A, &p) == LIG_OK && own_verify(&d, &p) == LIG_OK,
      "lig dangling accepts: the proof of the true product verifies");
  lig_proof_free(&p);
  row(ok && lig_prove_forced(&d.c, &d.w, SEED_A, tw, 2, &p) == LIG_OK && own_verify(&d, &p) == LIG_ERR_QUAD_ZERO,
      "lig dangling refuses: a wrong product in z and v fails the quadratic test on H");
  lig_proof_free(&p);
  row(ok && lig_prove_forced(&d.c, &d.w, SEED_A, tw, 1, &p) == LIG_OK && own_verify(&d, &p) == LIG_ERR_LINEAR_SUM,
      "lig dangling refuses: a wrong z only fails the linear sum");
  lig_proof_free(&p);
  zk_free(&d.c);
}

/* The verifier result for the forced proof of F with the witness tweaks TW
 * and the change M1 of the mask m1 (NULL for none); the prover error when the
 * prover refuses. */
static LigErr tweaked(const Fixture *f, const uint64_t *tw, size_t tws, const ZkFr *m1) {
  LigBend b;
  LigProof p = {NULL, 0};
  LigErr e;
  memset(&b, 0, sizeof b);
  b.m1_add = m1;
  e = lig_prove_bent(&f->c, &f->w, SEED_A, tw, tws, &b, &p);
  if (e == LIG_OK) e = own_verify(f, &p);
  lig_proof_free(&p);
  return e;
}

/* Row c of the linear test has the power sigma^(c+1). The 12 tweaks make the
 * dangling witness of the input 4 (the value 0 and x are 4, z and the product
 * are 20) for the public input 3: the row 0 (the value 0 is the input 0) is
 * the only false row, and its error is 1. The sum over H less the right side
 * is then sigma + k M1. With M1 = -1/k that is sigma - 1, so the verifier
 * refuses. With powers from sigma^0 it is 1 + k M1 = 0 for each sigma: the
 * mask hides the false row. */
static void sigma_rows(void) {
  const ZkFr zero = zk_fr_u64(0), minus = fr_minus_one();
  Fixture d;
  LigParams s;
  uint64_t tw[12];
  ZkFr kk, inv, m1, km;
  size_t i;
  int ok;
  fix_dangling(&d);
  memset(&s, 0, sizeof s);
  ok = lig_params(&d.c, &s) == LIG_OK;
  tw[0] = lig_at_value(&s, 0);
  tw[1] = lig_at_x(&s, 0);
  for (i = 0; i < 5; i++) {
    tw[2 + i] = lig_at_z(&s, 0);
    tw[7 + i] = lig_at_value(&s, d.mul);
  }
  kk = zk_fr_u64(s.k);
  inv = zero;
  ok = ok && zk_fr_inv(&kk, &inv);
  m1 = zk_fr_sub(&zero, &inv);
  km = zk_fr_mul(&kk, &m1);
  ok = ok && fr_eq(&km, &minus);
  row(ok && tweaked(&d, tw, 12, NULL) == LIG_ERR_LINEAR_SUM,
      "lig sigma: the witness of the input 4 fails the linear sum for the public input 3");
  row(ok && tweaked(&d, tw, 12, &m1) == LIG_ERR_LINEAR_SUM,
      "lig sigma: a mask m1 with the sum -1 does not hide the false row 0 (the powers start at sigma^1)");
  zk_free(&d.c);
}

/* The prover-side rows (D107 Open (a)): no verifier sees a prover with masks,
 * free values or salts of 0, so these rows read the view of lig_prove_view. */
static int fr_cmp(const void *a, const void *b) {
  const ZkFr *x = a, *y = b;
  return memcmp(x->limb, y->limb, sizeof x->limb);
}

/* The count of the COUNT values A that are 0 or equal to the value before
 * them in the sorted order (A is sorted in place). */
static size_t weak(ZkFr *a, size_t count) {
  const ZkFr zero = zk_fr_u64(0);
  size_t i, bad = 0;
  qsort(a, count, sizeof *a, fr_cmp);
  for (i = 0; i < count; i++) bad += (size_t)(fr_eq(&a[i], &zero) || (i > 0 && fr_eq(&a[i], &a[i - 1])));
  return bad;
}

typedef struct Rand {
  ZkFr *v;      /* the random values by family: free, u0, m1, m2 free, m2 b, salt */
  size_t at[7]; /* the start of each family, then the count of all */
  int shape;    /* 1 when m1 has the sum 0 over H and m2 is 0 on the witness points */
} Rand;

/* *O = the random values of the view VW; 0 when an allocation fails. The free
 * values of a polynomial are its values on the last k - l points of H. m1:
 * each coefficient but the one at k (it is minus the one at 0). m2 = a +
 * (X^k - 1) b: a is the sum of the low half and the high half, b is the high
 * half. */
static int rand_of(const LigParams *s, const LigView *vw, Rand *o) {
  const size_t k = s->k, open = s->k - s->l;
  const size_t size[6] = {s->rows * open, k, 2 * k - 1, open, k, s->n};
  const ZkFr zero = zk_fr_u64(0);
  const ZkFr *m1 = vw->mask + k, *m2 = m1 + 2 * k;
  ZkFr *buf = malloc(k * sizeof *buf), *v, sum;
  size_t r, j;
  for (j = 0, o->at[0] = 0; j < 6; j++) o->at[j + 1] = o->at[j] + size[j];
  o->v = v = malloc(o->at[6] * sizeof *v);
  o->shape = 0;
  if (buf == NULL || v == NULL) {
    free(buf);
    return 0;
  }
  for (r = 0; r < s->rows; r++) {
    memcpy(buf, vw->poly + r * k, k * sizeof *buf);
    (void)zk_ntt(buf, s->log_k);
    memcpy(v + r * open, buf + s->l, open * sizeof *v);
  }
  memcpy(v + o->at[1], vw->mask, k * sizeof *v);
  memcpy(v + o->at[2], m1, k * sizeof *v);
  memcpy(v + o->at[2] + k, m1 + k + 1, (k - 1) * sizeof *v);
  for (j = 0; j < k; j++) buf[j] = zk_fr_add(&m2[j], &m2[k + j]);
  (void)zk_ntt(buf, s->log_k);
  sum = zk_fr_add(&m1[0], &m1[k]);
  o->shape = fr_eq(&sum, &zero);
  for (j = 0; j < s->l; j++) o->shape = o->shape && fr_eq(&buf[j], &zero);
  memcpy(v + o->at[3], buf + s->l, open * sizeof *v);
  memcpy(v + o->at[4], m2 + k, k * sizeof *v);
  memcpy(v + o->at[5], vw->salt, s->n * sizeof *v);
  free(buf);
  return 1;
}

/* The count of the values that are not 0 and occur in X and in Y (X and Y
 * are sorted in place). */
static size_t shared(Rand *x, Rand *y) {
  const size_t nx = x->at[6], ny = y->at[6];
  ZkFr *all = malloc((nx + ny) * sizeof *all);
  size_t both;
  if (all == NULL) return nx + ny;
  memcpy(all, x->v, nx * sizeof *all);
  memcpy(all + nx, y->v, ny * sizeof *all);
  both = weak(all, nx + ny) - weak(x->v, nx) - weak(y->v, ny);
  free(all);
  return both;
}

/* 1 when the arrays of VW give the root in the proof P: the codeword of each
 * row polynomial and of each mask, then a leaf for each column, as in the
 * prover. */
static int view_root(const LigParams *s, const LigView *vw, const LigProof *p) {
  const unsigned log_n = s->log_k + LIG_RATE_LOG;
  const size_t k = s->k, n = s->n, rows = s->rows, len = rows + LIG_COL_EXTRA;
  ZkFr *code = calloc((rows + 3) * n, sizeof *code), *col = malloc(len * sizeof *col);
  uint8_t *leaf = malloc(n * ZK_MERKLE_BYTES);
  ZkMerkle t;
  size_t r, j;
  int ok = code != NULL && col != NULL && leaf != NULL;
  if (ok) {
    for (r = 0; r < rows; r++) memcpy(code + r * n, vw->poly + r * k, k * sizeof *code);
    memcpy(code + rows * n, vw->mask, k * sizeof *code);
    memcpy(code + (rows + 1) * n, vw->mask + k, 2 * k * sizeof *code);
    memcpy(code + (rows + 2) * n, vw->mask + 3 * k, 2 * k * sizeof *code);
    for (r = 0; r < rows + 3; r++) (void)zk_coset_ntt(code + r * n, log_n);
    for (j = 0; j < n; j++) {
      for (r = 0; r < rows + 3; r++) col[r] = code[r * n + j];
      col[len - 1] = vw->salt[j];
      zk_merkle_leaf(col, len, leaf + j * ZK_MERKLE_BYTES);
    }
    ok = zk_merkle_build(&t, log_n, leaf) == ZK_OK;
  }
  if (ok) {
    ok = memcmp(zk_merkle_root(&t), p->byte + P_ROOT, ZK_MERKLE_BYTES) == 0;
    zk_merkle_free(&t);
  }
  free(code);
  free(col);
  free(leaf);
  return ok;
}

/* 1 when the honest prover gives the proof P and the view V of F under SEED,
 * the verifier accepts P, and *O = the random values of V. */
static int viewed(const Fixture *f, const uint8_t *seed, const LigParams *s, LigView *v, LigProof *p, Rand *o) {
  return lig_prove_view(&f->c, &f->w, seed, v, p) == LIG_OK && own_verify(f, p) == LIG_OK && rand_of(s, v, o);
}

static void view_drop(LigView *v, LigProof *p, Rand *o) {
  lig_view_free(v);
  lig_proof_free(p);
  free(o->v);
}

/* The view rows of the fixture F. A family row counts the values of one
 * family that are 0 or occur two times in it; the two-families row counts
 * only a value that is in more than one family. */
static void view_rows(const char *name, const Fixture *f) {
  static const char *const what[6] = {"view: no free value of a witness row is 0 and no two are equal",
                                      "view: no coefficient of u0 is 0 and no two are equal",
                                      "view: no coefficient of m1 but the one at k is 0 and no two are equal",
                                      "view: no free value of m2 is 0 and no two are equal",
                                      "view: no b coefficient of m2 is 0 and no two are equal",
                                      "view: no salt is 0 and no two are equal"};
  LigParams s;
  LigView va = {NULL, NULL, NULL, {0}}, vb = {NULL, NULL, NULL, {0}};
  LigProof pa = {NULL, 0}, pb = {NULL, 0}, plain = {NULL, 0};
  Rand ra = {NULL, {0}, 0}, rb = {NULL, {0}, 0};
  size_t i, in = 0;
  int ok;
  memset(&s, 0, sizeof s);
  ok = lig_params(&f->c, &s) == LIG_OK && viewed(f, SEED_A, &s, &va, &pa, &ra) &&
       viewed(f, SEED_B, &s, &vb, &pb, &rb) && lig_prove(&f->c, &f->w, SEED_A, &plain) == LIG_OK;
  named_row(ok && pa.count == plain.count && memcmp(pa.byte, plain.byte, pa.count) == 0, name,
            "view: lig_prove_view gives the proof bytes of lig_prove");
  named_row(ok && view_root(&s, &va, &pa), name, "view: the arrays of the view give the root of the proof");
  named_row(ok && ra.shape, name, "view: m1 has the sum 0 over H, and m2 is 0 on the witness points of H");
  for (i = 0; i < 6; i++) {
    const size_t bad = ok ? weak(ra.v + ra.at[i], ra.at[i + 1] - ra.at[i]) : 1;
    in += bad;
    named_row(bad == 0, name, what[i]);
  }
  named_row(ok && weak(ra.v, ra.at[6]) == in, name, "view: no random value is in two families");
  named_row(ok && shared(&ra, &rb) == 0, name, "view: a second seed changes each random value");
  named_row(ok && memcmp(pa.byte + P_ROOT, pb.byte + P_ROOT, ZK_MERKLE_BYTES) != 0 &&
                memcmp(va.root_seed, vb.root_seed, sizeof va.root_seed) != 0,
            name, "view: two proofs with different roots have different root seeds");
  view_drop(&va, &pa, &ra);
  view_drop(&vb, &pb, &rb);
  lig_proof_free(&plain);
}

/* The random values depend on the witness (the hedge against a seed that
 * comes two times). The smoke witnesses with the weights 5 and 6 have the
 * same public values (0 times a weight is 0), so only the witness rows
 * differ: with one seed the two views share no random value. */
static void hedge_row(void) {
  Fixture a, b;
  LigParams s;
  LigView va = {NULL, NULL, NULL, {0}}, vb = {NULL, NULL, NULL, {0}};
  LigProof pa = {NULL, 0}, pb = {NULL, 0};
  Rand ra = {NULL, {0}, 0}, rb = {NULL, {0}, 0};
  int ok;
  fix_smoke(&a, 0, 0, 5);
  fix_smoke(&b, 0, 0, 6);
  memset(&s, 0, sizeof s);
  ok = lig_params(&a.c, &s) == LIG_OK && viewed(&a, SEED_A, &s, &va, &pa, &ra) &&
       viewed(&b, SEED_A, &s, &vb, &pb, &rb);
  row(ok && shared(&ra, &rb) == 0,
      "lig view: a second witness with the same public values and seed changes each random value");
  view_drop(&va, &pa, &ra);
  view_drop(&vb, &pb, &rb);
  zk_free(&a.c);
  zk_free(&b.c);
}

/* The verifier result for the proof of the forced prover with the changes
 * (AT, ADD, ADDS) of q and M1 of the mask m1; the prover error when the
 * prover refuses. */
static LigErr bent(const Fixture *f, const uint32_t *at, const ZkFr *add, size_t adds, const ZkFr *m1) {
  LigBend b;
  LigProof p = {NULL, 0};
  LigErr e;
  b.q_at = at;
  b.q_add = add;
  b.q_adds = adds;
  b.m1_add = m1;
  e = lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &b, &p);
  if (e == LIG_OK) e = own_verify(f, &p);
  lig_proof_free(&p);
  return e;
}

/* The forced prover changes q0, q1 or q2 after the masks and before the
 * column hash: the open columns give the root, so each row shows one verifier
 * check alone. The sum of x^j over H is 0 for 0 < j < k, and x^k - 1 is 0 on
 * H. P is the honest proof of F under SEED_A. */
static void bend_rows(const char *name, const Fixture *f, const LigProof *p) {
  const ZkFr one = zk_fr_u64(1), zero = zk_fr_u64(0);
  ZkFr pair[2];
  LigParams s;
  LigBend none;
  LigProof q = {NULL, 0};
  uint32_t at[2] = {0, 0};
  const int ok = lig_params(&f->c, &s) == LIG_OK;
  const uint32_t k = ok ? s.k : 0;
  pair[0] = zk_fr_sub(&zero, &one);
  pair[1] = one;
  memset(&none, 0, sizeof none);
  named_row(ok && lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &none, &q) == LIG_OK && q.count == p->count &&
                memcmp(q.byte, p->byte, p->count) == 0,
            name, "bend: no change gives the bytes of the honest proof");
  lig_proof_free(&q);
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_PROXIMITY, name, "bend: q0 + 1 fails the proximity test");
  at[0] = k - 1;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_PROXIMITY, name,
            "bend: q0 + x^(k-1) fails the proximity test");
  at[0] = k;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_LINEAR_SUM, name, "bend: q1 + 1 fails the linear sum");
  at[0] = 2 * k;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_LINEAR_SUM, name, "bend: q1 + x^k fails the linear sum");
  at[0] = k + 1;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_LINEAR, name,
            "bend: q1 + x keeps the sum over H and fails the linear test at an open column");
  at[0] = k;
  at[1] = 2 * k;
  named_row(ok && bent(f, at, pair, 2, NULL) == LIG_ERR_LINEAR, name,
            "bend: q1 + x^k - 1 keeps the sum over H and fails the linear test at an open column");
  at[0] = 3 * k;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_QUAD_ZERO, name, "bend: q2 + 1 is not 0 on H");
  at[1] = 4 * k;
  named_row(ok && bent(f, at, pair, 2, NULL) == LIG_ERR_QUAD, name,
            "bend: q2 + x^k - 1 stays 0 on H and fails the quadratic test at an open column");
  at[0] = 5 * k;
  named_row(ok && bent(f, at, &one, 1, NULL) == LIG_ERR_WITNESS, name,
            "bend: the prover refuses the q position 5 k");
  named_row(ok && bent(f, NULL, NULL, 0, &one) == LIG_ERR_LINEAR_SUM, name,
            "bend: a mask m1 with a sum over H that is not 0 fails the linear sum");
}

static void lig_rows(void) {
  Fixture a, b, bad;
  LigProof smoke = {NULL, 0}, gbits = {NULL, 0};
  fix_smoke(&a, 3, 15, 5);
  fix_smoke(&b, 4, 28, 7);
  fix_smoke(&bad, 3, 15, 6);
  family_rows("smoke", &a, &b, &bad, &smoke);
  tamper_rows(&a, &smoke);
  refusal_rows(&a, &smoke);
  bend_rows("smoke", &a, &smoke);
  view_rows("smoke", &a);
  zk_free(&a.c);
  zk_free(&b.c);
  zk_free(&bad.c);
  fix_gbits(&a, UINT64_MAX);
  fix_gbits(&b, 12345);
  fix_gbits(&bad, UINT64_MAX);
  bad.weight[0] = zk_fr_u64(0); /* the sum of the bits is not x */
  family_rows("gbits", &a, &b, &bad, &gbits);
  bend_rows("gbits", &a, &gbits);
  view_rows("gbits", &a);
  bad.weight[0] = zk_fr_u64(3); /* the sum is x again (3 + 0 for 1 + 2), but 3 is not a bit */
  bad.weight[1] = zk_fr_u64(0);
  named_row(refused(&bad), "gbits", "refuses: the prover refuses a weight 3 with the right sum; the forced proof fails");
  dangling_rows();
  sigma_rows();
  hedge_row();
  if (!failed) printf("lig rows: passed (proof bytes: smoke %zu, gbits %zu)\n", smoke.count, gbits.count);
  lig_proof_free(&smoke);
  lig_proof_free(&gbits);
  zk_free(&a.c);
  zk_free(&b.c);
  zk_free(&bad.c);
}

/* The circuit NAME of the prove and verify modes. 0 when there is no such
 * name. */
static int fix_named(const char *name, Fixture *f) {
  if (strcmp(name, "smoke") == 0) {
    fix_smoke(f, 3, 15, 5);
    return 1;
  }
  if (strcmp(name, "gbits") == 0) {
    fix_gbits(f, UINT64_MAX);
    return 1;
  }
  fprintf(stderr, "ligtool: no circuit %s (smoke, gbits)\n", name);
  return 0;
}

/* SEED = LIG_SEED_BYTES bytes of /dev/urandom. 0 when the read fails. */
static int random_seed(uint8_t seed[LIG_SEED_BYTES]) {
  FILE *in = fopen("/dev/urandom", "rb");
  int ok;
  if (in == NULL) return 0;
  setvbuf(in, NULL, _IONBF, 0);
  ok = fread(seed, 1, (size_t)LIG_SEED_BYTES, in) == (size_t)LIG_SEED_BYTES;
  fclose(in);
  return ok;
}

static int prove_mode(const char *name, const char *path) {
  uint8_t seed[LIG_SEED_BYTES];
  Fixture f;
  LigProof p = {NULL, 0};
  FILE *out;
  LigErr e;
  int ok;
  if (!fix_named(name, &f)) return 2;
  if (!random_seed(seed)) {
    zk_free(&f.c);
    fprintf(stderr, "ligtool: cannot read a seed from /dev/urandom\n");
    return 2;
  }
  e = lig_prove(&f.c, &f.w, seed, &p);
  zk_free(&f.c);
  if (e != LIG_OK) {
    fprintf(stderr, "ligtool: prove %s: %s\n", name, lig_err_text(e));
    return 1;
  }
  out = fopen(path, "wb");
  ok = out != NULL && fwrite(p.byte, 1, p.count, out) == p.count;
  if (out != NULL) ok = fclose(out) == 0 && ok;
  if (ok) printf("%s: %zu proof bytes\n", name, p.count);
  if (!ok) fprintf(stderr, "ligtool: cannot write %s\n", path);
  lig_proof_free(&p);
  return ok ? 0 : 2;
}

static int verify_mode(const char *name, const char *path) {
  Fixture f;
  FILE *in;
  uint8_t *byte = NULL;
  long size = -1;
  size_t got = 0;
  LigErr e;
  if (!fix_named(name, &f)) return 2;
  in = fopen(path, "rb");
  if (in != NULL && fseek(in, 0, SEEK_END) == 0) size = ftell(in);
  if (size >= 0 && fseek(in, 0, SEEK_SET) == 0) byte = malloc((size_t)size + 1);
  if (byte != NULL) got = fread(byte, 1, (size_t)size, in);
  if (in != NULL) fclose(in);
  if (byte == NULL || got != (size_t)size) {
    fprintf(stderr, "ligtool: cannot read %s\n", path);
    free(byte);
    zk_free(&f.c);
    return 2;
  }
  e = lig_verify(&f.c, f.input, f.c.inputs, f.output, f.c.outputs, byte, got);
  free(byte);
  zk_free(&f.c);
  printf("%s: %s\n", name, lig_err_text(e));
  return e == LIG_OK ? 0 : 1;
}

/* Writes the 4 words of A (64 bits for each, low word first) to IN. */
static void wk_put(FILE *in, const ZkFr *a) {
  unsigned q;
  for (q = 0; q < ZK_LIMBS / 2; q++)
    fprintf(in, " %llu", (unsigned long long)(a->limb[2 * q] | (uint64_t)a->limb[2 * q + 1] << 32));
}

/* Reads one out line into A; 0 when the line is not exactly 4 words. */
static int wk_get(FILE *out, ZkFr *a) {
  char line[128], more[2];
  unsigned long long w[4];
  unsigned q;
  int ok = fgets(line, sizeof line, out) != NULL &&
           sscanf(line, "%llu %llu %llu %llu %1s", &w[0], &w[1], &w[2], &w[3], more) == 4;
  for (q = 0; q < 4 && ok; q++) {
    a->limb[2 * q] = (uint32_t)w[q];
    a->limb[2 * q + 1] = (uint32_t)(w[q] >> 32);
  }
  return ok;
}

/* The frntt rows (S8 U1, D190): wk_a is the array of one call; 2^15
   elements is the largest array of S7. */
enum { WK_BIG = 15 };

static ZkFr wk_a[1u << WK_BIG];

/* wk_a := the next 2^LOG samples. */
static void wk_fill(unsigned log) {
  uint32_t i;
  for (i = 0; i < ((uint32_t)1 << log); i++) wk_a[i] = fr_sample();
}

/* One frntt call line: the mode, the log and the 4 words of each of the
   2^LOG elements of wk_a. */
static void wk_ntt_put(FILE *in, unsigned mode, unsigned log) {
  uint32_t i;
  fprintf(in, "\nfrntt %u %u", mode, log);
  for (i = 0; i < ((uint32_t)1 << log); i++) wk_put(in, &wk_a[i]);
}

/* Reads one out line; 0 when the line is not exactly the 4 words of each of
   the 2^LOG elements of wk_a. The line is read to its end in each case. */
static int wk_ntt_get(FILE *out, unsigned log) {
  uint32_t i;
  unsigned q;
  int ok = 1, c;
  for (i = 0; i < ((uint32_t)1 << log) && ok; i++)
    for (q = 0; q < ZK_LIMBS / 2 && ok; q++) {
      unsigned long long w;
      ok = fscanf(out, "%llu", &w) == 1 && (uint32_t)w == wk_a[i].limb[2 * q] &&
           (uint32_t)(w >> 32) == wk_a[i].limb[2 * q + 1];
    }
  c = getc(out);
  ok = ok && c == '\n';
  while (c != '\n' && c != EOF) c = getc(out);
  return ok;
}

/* Writes the 32 bytes of H as 4 words (64 bits for each, low byte first). */
static void wk_hash_put(FILE *in, const uint8_t h[ZK_MERKLE_BYTES]) {
  unsigned q, k;
  for (q = 0; q < ZK_MERKLE_BYTES / 8; q++) {
    uint64_t w = 0;
    for (k = 8; k > 0; k--) w = w << 8 | h[8 * q + k - 1];
    fprintf(in, " %llu", (unsigned long long)w);
  }
}

/* Reads one out line; 0 when the line is not exactly the 4 words of the 32
   bytes of H. */
static int wk_hash_get(FILE *out, const uint8_t h[ZK_MERKLE_BYTES]) {
  ZkFr got;
  unsigned k;
  int ok = wk_get(out, &got);
  for (k = 0; k < ZK_MERKLE_BYTES && ok; k++) ok = (uint8_t)(got.limb[k / 4] >> (8 * (k % 4))) == h[k];
  return ok;
}

/* Writes one mcheck line and returns zk_merkle_check on the same values. */
static int wk_check_put(FILE *in, const uint8_t *root, unsigned log, const uint32_t *idx, unsigned count,
                        const uint8_t *leaf, const uint8_t *sib, unsigned hashes) {
  unsigned k;
  fprintf(in, "\nmcheck %u %u %u", log, count, hashes);
  wk_hash_put(in, root);
  for (k = 0; k < count; k++) fprintf(in, " %u", (unsigned)idx[k]);
  for (k = 0; k < count; k++) wk_hash_put(in, leaf + (size_t)k * ZK_MERKLE_BYTES);
  for (k = 0; k < hashes; k++) wk_hash_put(in, sib + (size_t)k * ZK_MERKLE_BYTES);
  return zk_merkle_check(root, log, idx, count, leaf, sib, hashes);
}

/* The 16 mcheck lines of D209 (S8 U2): trees over 2^1, 2^4 and 2^11 leaf
   hashes (one fr_sample element each); the opens {0}, {2^log - 1}, the pair
   {2j, 2j + 1} (j = 2^log / 4) and, at log 11, 309 sorted random indexes
   (selection sampling), sib from zk_merkle_open; then 6 calls on the 309
   indexes that zk_merkle_check refuses: a changed sib byte, a changed leaf
   hash byte, idx not increasing, idx = 2^11, hashes + 1 and hashes - 1. WANT
   gets zk_merkle_check of each line. 0 when a tree or an open fails. */
static int wk_check_lines(FILE *in, int want[16]) {
  static const unsigned logs[3] = {1, 4, 11}, counts[4] = {1, 1, 2, 0};
  static uint8_t all[2048 * ZK_MERKLE_BYTES], leaf[309 * ZK_MERKLE_BYTES], sib[(309 * 11 + 1) * ZK_MERKLE_BYTES];
  static uint32_t idx[309];
  ZkMerkle t = {NULL, 0};
  ZkFr e;
  size_t hashes = 0;
  uint32_t first[4] = {0, 0, 0, 0}, keep;
  unsigned i, j, k, n, count, c = 0;
  int ok = 1;
  for (i = 0; i < 3 && ok; i++) {
    n = 1u << logs[i];
    first[1] = n - 1;
    first[2] = 2 * (n / 4);
    for (j = 0; j < n; j++) {
      e = fr_sample();
      zk_merkle_leaf(&e, 1, all + (size_t)j * ZK_MERKLE_BYTES);
    }
    zk_merkle_free(&t);
    ok = zk_merkle_build(&t, logs[i], all) == ZK_OK;
    for (k = 0; k < 4 && ok; k++) {
      count = counts[k];
      idx[0] = first[k];
      idx[1] = first[k] + 1;
      for (j = 0; k == 3 && i == 2 && j < n; j++)
        if (mix64() % (n - j) < 309u - count) idx[count++] = j;
      for (j = 0; j < count; j++)
        memcpy(leaf + (size_t)j * ZK_MERKLE_BYTES, all + (size_t)idx[j] * ZK_MERKLE_BYTES, ZK_MERKLE_BYTES);
      ok = count == 0 || zk_merkle_open(&t, idx, count, sib, &hashes) == ZK_OK;
      if (ok && count > 0) want[c++] = wk_check_put(in, zk_merkle_root(&t), logs[i], idx, count, leaf, sib, hashes);
    }
  }
  if (ok) {
    const uint8_t *root = zk_merkle_root(&t);
    sib[5] ^= 1;
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes);
    sib[5] ^= 1;
    leaf[40] ^= 1;
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes);
    leaf[40] ^= 1;
    keep = idx[0];
    idx[0] = idx[1];
    idx[1] = keep;
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes);
    idx[1] = idx[0];
    idx[0] = keep;
    keep = idx[308];
    idx[308] = 2048;
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes);
    idx[308] = keep;
    memcpy(sib + hashes * ZK_MERKLE_BYTES, sib, ZK_MERKLE_BYTES);
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes + 1);
    want[c++] = wk_check_put(in, root, 11, idx, 309, leaf, sib, hashes - 1);
  }
  zk_merkle_free(&t);
  return ok && c == 16;
}

/* The fsroot lines of D209 (S8 U2): one native proof of the smallest
   family (smoke 0 0 5 under SEED_A) as one line in the D234 layout (cw,
   inputs, outputs, the 4 root words, the 5 head words log_k l n vrows trows,
   the cw circuit words: inputs weights outputs vals instrs, then the code
   words; then 8 limb words for each input and each output element), then a
   line of 11 words (a trap). DIG gets lig_circuit_digest, SEED the view
   root_seed. 0 when the params or the proof fail; then the first line is a
   line of 1 word (a trap). */
static int wk_fsroot_lines(FILE *in, uint8_t dig[64], uint8_t seed[LIG_ROOT_SEED_BYTES]) {
  Fixture f;
  LigParams s;
  LigView v = {NULL, NULL, NULL, {0}};
  LigProof p = {NULL, 0};
  size_t i;
  unsigned q;
  int ok;
  fix_smoke(&f, 0, 0, 5);
  memset(&s, 0, sizeof s);
  ok = lig_params(&f.c, &s) == LIG_OK && lig_prove_view(&f.c, &f.w, SEED_A, &v, &p) == LIG_OK;
  if (ok) {
    const uint32_t head[10] = {(uint32_t)s.log_k, (uint32_t)s.l,  (uint32_t)s.n, (uint32_t)s.vrows, (uint32_t)s.trows,
                               f.c.inputs,        f.c.weights,    f.c.outputs,   f.c.vals,          f.c.instrs};
    lig_circuit_digest(&f.c, dig);
    memcpy(seed, v.root_seed, LIG_ROOT_SEED_BYTES);
    fprintf(in, "\nfsroot %u %u %u", (unsigned)(5 + f.c.code.count), (unsigned)f.c.inputs, (unsigned)f.c.outputs);
    wk_hash_put(in, p.byte + P_ROOT);
    for (q = 0; q < 10; q++) fprintf(in, " %u", (unsigned)head[q]);
    for (i = 0; i < f.c.code.count; i++) fprintf(in, " %u", (unsigned)f.c.code.word[i]);
    for (i = 0; i < (size_t)f.c.inputs * ZK_LIMBS; i++)
      fprintf(in, " %u", (unsigned)f.w.input[i / ZK_LIMBS].limb[i % ZK_LIMBS]);
    for (i = 0; i < (size_t)f.c.outputs * ZK_LIMBS; i++)
      fprintf(in, " %u", (unsigned)f.w.output[i / ZK_LIMBS].limb[i % ZK_LIMBS]);
  } else
    fputs("\nfsroot 0", in);
  fputs("\nfsroot 0 1 2 3 4 5 6 7 8 9 10", in);
  lig_view_free(&v);
  lig_proof_free(&p);
  zk_free(&f.c);
  return ok;
}

/* Reads one out line; bit 0 when its first 8 words are the 64 bytes of DIG,
   bit 1 when its last 8 words are the 64 bytes of SEED (low byte first in
   each word). 0 when the line is not exactly 16 words. The line is read to
   its end in each case. */
static unsigned wk_fsroot_get(FILE *out, const uint8_t dig[64], const uint8_t seed[64]) {
  unsigned long long w;
  unsigned k, j, good = 3;
  int ok = 1, c;
  for (k = 0; k < 16 && ok; k++) {
    ok = fscanf(out, "%llu", &w) == 1;
    for (j = 0; j < 8 && ok; j++)
      if ((uint8_t)(w >> (8 * j)) != (k < 8 ? dig : seed)[8 * (k % 8) + j]) good &= k < 8 ? 2u : 1u;
  }
  c = getc(out);
  ok = ok && c == '\n';
  while (c != '\n' && c != EOF) c = getc(out);
  return ok ? good : 0;
}

/* The fscols rows (S8 U2, D246): the proof of smoke 0 0 5 under SEED_A,
   kept from the in lines to the read of the out line (the read needs the
   proof bytes); wk_cols_free frees it. */
typedef struct WkCols {
  Fixture f;
  LigParams s;
  LigView v;
  LigProof p;
  int ok;
} WkCols;

enum { WK_COLS = 309 };
static WkCols wk_cols_none;

/* The u32 at IN, low byte first. */
static uint32_t wk_u32(const uint8_t *in) {
  return (uint32_t)in[0] | (uint32_t)in[1] << 8 | (uint32_t)in[2] << 16 | (uint32_t)in[3] << 24;
}

/* *A = the 32 bytes IN, 8 limbs (as fr_get of lig.c). */
static void wk_fr_bytes(const uint8_t *in, ZkFr *a) {
  unsigned i;
  for (i = 0; i < ZK_LIMBS; i++) a->limb[i] = wk_u32(in + 4 * i);
}

/* Writes the fscols line of D245 for the proof in C: "fscols n qw" (qw = 20
   k), the 8 root seed words, then the 5 k q elements from proof byte P_Q (4
   words each); then a line of 9 words (a trap). 0 when the params or the
   proof fail; then the first line is a line of 1 word (a trap). */
static int wk_fscols_lines(FILE *in, WkCols *c) {
  const LigView v0 = {NULL, NULL, NULL, {0}};
  const LigProof p0 = {NULL, 0};
  uint32_t i;
  c->v = v0;
  c->p = p0;
  memset(&c->s, 0, sizeof c->s);
  fix_smoke(&c->f, 0, 0, 5);
  c->ok = lig_params(&c->f.c, &c->s) == LIG_OK && lig_prove_view(&c->f.c, &c->f.w, SEED_A, &c->v, &c->p) == LIG_OK;
  if (c->ok) {
    fprintf(in, "\nfscols %u %u", (unsigned)c->s.n, (unsigned)(20u * c->s.k));
    wk_hash_put(in, c->v.root_seed);
    wk_hash_put(in, c->v.root_seed + 32);
    for (i = 0; i < 5u * c->s.k; i++) wk_hash_put(in, c->p.byte + P_Q + (size_t)i * P_FR);
  } else
    fputs("\nfscols 0", in);
  fputs("\nfscols 0 1 2 3 4 5 6 7 8", in);
  return c->ok;
}

/* The fsch lines (S8 U2, D209, D251): seed 0 = the root seed of the fscols
   proof in C (64 zero bytes when it is not built), seeds 1 and 2 = 64
   random bytes; for each seed, dom 0 .. 3 and at 0, 1, 308, 2^32 + 5: the
   line "fsch", the 8 seed words, dom, at (48 lines); then a call with 9
   words (a trap). 0 when a random read fails. */
enum { WK_FSCH = 48 };
static const uint64_t wk_fsch_at[4] = {0, 1, 308, ((uint64_t)1 << 32) + 5};

static int wk_fsch_lines(FILE *in, const WkCols *c, uint8_t seed[3][64]) {
  unsigned i;
  int ok = random_seed(seed[1]) && random_seed(seed[1] + 32) && random_seed(seed[2]) && random_seed(seed[2] + 32);
  if (c->ok) memcpy(seed[0], c->v.root_seed, 64);
  for (i = 0; i < WK_FSCH; i++) {
    fputs("\nfsch", in);
    wk_hash_put(in, seed[i / 16]);
    wk_hash_put(in, seed[i / 16] + 32);
    fprintf(in, " %u %llu", (i / 4) % 4, (unsigned long long)wk_fsch_at[i % 4]);
  }
  fputs("\nfsch 0 1 2 3 4 5 6 7 8", in);
  return ok;
}

/* The count of the 48 fsch out lines that are exactly the 8 limbs of
   lig_challenge for the seed, dom and at of the line; each line is read
   to its end. */
static unsigned wk_fsch_get(FILE *out, uint8_t seed[3][64]) {
  unsigned long long w;
  unsigned i, j, good = 0;
  int ok, ch;
  ZkFr want;
  for (i = 0; i < WK_FSCH; i++) {
    want = lig_challenge(seed[i / 16], (uint8_t)((i / 4) % 4), wk_fsch_at[i % 4]);
    ok = 1;
    for (j = 0; j < ZK_LIMBS && ok; j++) ok = fscanf(out, "%llu", &w) == 1 && w == want.limb[j];
    ch = getc(out);
    good += ok && ch == '\n' ? 1u : 0u;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The parse lines (S8 U2, D258): 8 cases of the fscols proof in C, then 2
   traps. wk_parse_r = r, the 8 limbs low first (the m1 limbs + 1). */
enum { WK_PARSE = 8 };
static const uint32_t wk_parse_r[8] = {0xf0000001u, 0x43e1f593u, 0x79b97091u, 0x2833e848u,
                                       0x8181585du, 0xb85045b6u, 0xe131a029u, 0x30644e72u};

/* Case I of the parse lines in BUF (count + 40 bytes), N := its count: 0
   the native bytes; 1 count - 1; 2 count + 32 (zero bytes added); 3 version
   3; 4 the column word 308; 5 hashes = 309 (log_k + 2) + 1; 6 q element 0 =
   r; 7 column element 0 = r. WANT is the layout of wk_parse_lines; the
   cases 5 and 7 change no byte when WANT 0 is not 0. */
static void wk_parse_case(const WkCols *c, const uint64_t want[6], unsigned i, uint8_t *buf, size_t *n) {
  uint8_t *at = buf + (i == 7 ? want[2] : 48);
  uint32_t big = 309u * ((uint32_t)c->s.log_k + 2u) + 1u;
  unsigned j;
  memset(buf, 0, c->p.count + 40);
  memcpy(buf, c->p.byte, c->p.count);
  *n = c->p.count + (i == 2 ? 32u : 0u) - (i == 1 ? 1u : 0u);
  if (i == 3) buf[0] = 3;
  if (i == 4) buf[12] = 0x34;
  if (i == 4) buf[13] = 0x01;
  for (j = 0; j < 4 && i == 5 && want[0] == 0; j++) buf[want[3] + j] = (uint8_t)(big >> (8 * j));
  for (j = 0; j < 32 && (i == 6 || (i == 7 && want[0] == 0)); j++)
    at[j] = (uint8_t)(wk_parse_r[j / 4] >> (8 * (j % 4)));
}

/* The parse lines: for each case the line "parse", n, log_k, rows and the
   bytes, 8 in each word, low byte first; then "parse 9 9 1 0" (4 words for 9
   bytes, the entry trap) and "parse 0 8 1" (log_k 8, the kernel trap). WANT
   := the result and the layout of the native proof: 0, 48, col, cnt, sib,
   hashes (WANT 0 = 1 when the proof is not built or sib + 32 hashes is not
   its count). 1 when lig_verify gives LIG_ERR_FORMAT for the cases 1 .. 7. */
static int wk_parse_lines(FILE *in, const WkCols *c, uint64_t want[6]) {
  const Fixture *f = &c->f;
  unsigned log_k = c->ok ? (unsigned)c->s.log_k : 9u, i, b;
  uint8_t *buf = c->ok ? calloc(c->p.count + 40, 1) : NULL;
  int ok = buf != NULL;
  size_t n = 0, j;
  want[1] = 48;
  want[2] = 48 + ((uint64_t)160 << log_k);
  want[3] = want[2] + 9888 * ((uint64_t)c->s.rows + 4);
  want[4] = want[3] + 4;
  want[5] = 0;
  for (b = 0; b < 4 && ok && want[4] <= c->p.count; b++) want[5] |= (uint64_t)c->p.byte[want[3] + b] << (8 * b);
  want[0] = ok && want[4] + 32 * want[5] == c->p.count ? 0 : 1;
  for (i = 0; i < WK_PARSE; i++) {
    if (buf != NULL) wk_parse_case(c, want, i, buf, &n);
    fprintf(in, "\nparse %llu %u %llu", (unsigned long long)n, log_k, (unsigned long long)c->s.rows);
    for (j = 0; j < (n + 7) / 8; j++) fprintf(in, " %llu", (unsigned long long)wk_parse_word(buf + 8 * j));
    ok = ok && (i == 0 || lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, buf, n) ==
                              LIG_ERR_FORMAT);
  }
  fputs("\nparse 9 9 1 0\nparse 0 8 1", in);
  free(buf);
  return ok;
}

/* The parse out lines: NATIVE := 1 when line 0 is the 6 words of WANT; the
   count of the lines 1 .. 7 whose first word is 7 (the other words are not
   written on a refusal). Each line is read to its end. */
static unsigned wk_parse_get(FILE *out, const uint64_t want[6], int *native) {
  unsigned long long w;
  unsigned i, j, good = 0;
  int ok, ch;
  for (i = 0; i < WK_PARSE; i++) {
    ok = 1;
    for (j = 0; j < (i == 0 ? 6u : 1u) && ok; j++)
      ok = fscanf(out, "%llu", &w) == 1 && w == (i == 0 ? want[j] : 7u);
    ch = getc(out);
    good += i > 0 && ok ? 1u : 0u;
    *native = i == 0 ? ok && ch == '\n' : *native;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The vhead lines (S8 U3, D279 step 1, D282): the entry words of D281 for
   the fscols proof in C: line 0 the native bytes; lines 1 .. 7 the parse
   cases 1 .. 7 of wk_parse_case; line 8 a changed sib byte (cnt + 4); line
   9 a changed root byte; line 10 column element 0 with its low byte + 1;
   then a line of 10 words (a trap: the word count). The group of a line:
   0 (line 0), 1 (lines 1 .. 7), 2 (lines 8 .. 10); the lig_verify result
   and the kernel code of each group. */
enum { WK_VHEAD = 11 };
static const unsigned wk_vhead_group[WK_VHEAD] = {0, 1, 1, 1, 1, 1, 1, 1, 2, 2, 2};
static const unsigned wk_vhead_lig[3] = {LIG_OK, LIG_ERR_FORMAT, LIG_ERR_MERKLE};
static const unsigned wk_vhead_code[3] = {0, 7, 8};

/* wk_vhead_core (test/wkframe.h) of the circuit, the params and the public values of C. */
static void wk_vhead_put(FILE *in, const char *name, const WkCols *c, const uint8_t *buf, size_t n) {
  wk_vhead_core(in, name, &c->f.c, &c->s, c->f.input, c->f.output, buf, n);
}

/* Writes the 11 vhead lines and the trap line; CODE gets lig_verify of each
   line. WANT is the layout of wk_parse_lines. 1 when the proof is built and
   CODE is wk_vhead_lig of the group of each line; else 12 lines "vhead 0"
   (traps) and 0. */
static int wk_vhead_lines(FILE *in, const WkCols *c, const uint64_t want[6], unsigned code[WK_VHEAD]) {
  const Fixture *f = &c->f;
  uint8_t *buf = c->ok && want[0] == 0 ? calloc(c->p.count + 40, 1) : NULL;
  size_t n = 0;
  unsigned i;
  int ok = 1;
  if (buf == NULL) {
    for (i = 0; i <= WK_VHEAD; i++) fputs("\nvhead 0", in);
    return 0;
  }
  for (i = 0; i < WK_VHEAD; i++) {
    wk_parse_case(c, want, i < WK_PARSE ? i : 0u, buf, &n);
    if (i == 8) buf[want[4]] = (uint8_t)(buf[want[4]] ^ 1u);
    if (i == 9) buf[P_ROOT] = (uint8_t)(buf[P_ROOT] ^ 1u);
    if (i == 10) buf[want[2]] = (uint8_t)(buf[want[2]] + 1u);
    code[i] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, buf, n);
    wk_vhead_put(in, "vhead", c, buf, n);
    ok = ok && code[i] == wk_vhead_lig[wk_vhead_group[i]];
  }
  fputs("\nvhead 0 1 2 3 4 5 6 7 8 9", in);
  free(buf);
  return ok;
}

/* The vhead out lines: bit 0 when line 0 is exactly 350 words (not m): code
   0, seed2, idx = lig_columns(seed2), then the limbs (as fr_get) of q[0],
   q[5k - 1], col[0] and the last col element of the proof bytes; bit 1
   (lines 1 .. 7) and bit 2 (lines 8 .. 10) when the first word of each
   line is wk_vhead_code and CODE of the line. Each line is read to its
   end. NAT gets lig_columns(seed2) of line 0. */
static unsigned wk_vhead_get(FILE *out, const WkCols *c, const uint64_t want[6], const unsigned code[WK_VHEAD],
                             uint32_t nat[WK_COLS]) {
  static unsigned long long got[350];
  uint8_t seed2[64] = {0};
  const size_t at[4] = {P_Q, P_Q + ((size_t)5 * c->s.k - 1) * P_FR, (size_t)want[2], (size_t)want[3] - P_FR};
  ZkFr e;
  unsigned i, k, good = 7;
  int ok, ch;
  for (i = 0; i < WK_VHEAD; i++) {
    ok = 1;
    for (k = 0; k < (i == 0 ? 350u : 1u) && ok; k++) ok = fscanf(out, "%llu", &got[k]) == 1;
    ch = getc(out);
    ok = ok && got[0] == wk_vhead_code[wk_vhead_group[i]] && got[0] == code[i] &&
         (i > 0 || ch == '\n');
    for (k = 0; k < 64 && ok && i == 0; k++) seed2[k] = (uint8_t)(got[1 + k / 8] >> (8 * (k % 8)));
    ok = ok && (i > 0 || lig_columns(seed2, &c->s, nat) == LIG_OK);
    for (k = 0; k < WK_COLS && ok && i == 0; k++) ok = got[9 + k] == nat[k];
    for (k = 0; k < 32 && ok && i == 0; k++) {
      wk_fr_bytes(c->p.byte + at[k / 8], &e);
      ok = got[318 + k] == e.limb[k % 8];
    }
    good &= ok ? 7u : ~(1u << wk_vhead_group[i]);
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The frpow lines (S8 U3, D278, Q-S8-10): the base SAMPLE[i] (4 words) and
   e = wk_frpow_e[i] for i < 6, then a line of 4 words (a trap: the word
   count). */
enum { WK_FRPOW = 6 };
static const uint32_t wk_frpow_e[WK_FRPOW] = {0u, 1u, 2u, 2147483653u, 4294967295u, 2654435769u};

static void wk_frpow_lines(FILE *in, const ZkFr sample[WK_FRPOW]) {
  unsigned i;
  for (i = 0; i < WK_FRPOW; i++) {
    fputs("\nfrpow", in);
    wk_put(in, &sample[i]);
    fprintf(in, " %u", (unsigned)wk_frpow_e[i]);
  }
  fputs("\nfrpow 1 2 3 4", in);
}

/* 1 when the out line of each frpow line is zk_fr_pow(SAMPLE[i], e[i]). */
static int wk_frpow_get(FILE *out, const ZkFr sample[WK_FRPOW]) {
  uint32_t e[ZK_LIMBS] = {0};
  ZkFr got, want;
  unsigned i;
  int ok = 1;
  for (i = 0; i < WK_FRPOW; i++) {
    e[0] = wk_frpow_e[i];
    want = zk_fr_pow(&sample[i], e);
    ok = wk_get(out, &got) && fr_eq(&got, &want) && ok;
  }
  return ok;
}

/* The vprox lines (S8 U3, D278, Q-S8-10): the vhead words of the native
   proof (code 0) and of the proof with q0 + 1 (lig_prove_bent: lig_verify
   gives 9), then a line of 10 words (a trap: the word count). CODE gets
   lig_verify of the bent proof. 1 when the bent proof is built; else 3 lines
   "vprox 0" (traps) and 0. */
static int wk_vprox_lines(FILE *in, const WkCols *c, unsigned *code) {
  static const uint32_t at[1] = {0};
  const ZkFr one = zk_fr_u64(1);
  const LigBend b = {at, &one, 1, NULL};
  const Fixture *f = &c->f;
  LigProof q = {NULL, 0};
  if (!(c->ok && lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &b, &q) == LIG_OK)) {
    fputs("\nvprox 0\nvprox 0\nvprox 0", in);
    lig_proof_free(&q);
    return 0;
  }
  *code = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, q.byte, q.count);
  wk_vhead_put(in, "vprox", c, c->p.byte, c->p.count);
  wk_vhead_put(in, "vprox", c, q.byte, q.count);
  fputs("\nvprox 0 1 2 3 4 5 6 7 8 9", in);
  lig_proof_free(&q);
  return 1;
}

/* The vprox out lines (Q-S8-10: 2473 words, word 0 the code, words 1 + 8 j
   to 8 + 8 j the limbs of eta j): bit 0 when line 0 is exactly 2473 words,
   code 0 and eta j = 5 w^idx_j for each column j (w = zk_fr_root(log_k +
   2), IDX = lig_columns(seed2) of wk_vhead_get); bit 1 when the first word
   of line 1 is 9 and CODE. Each line is read to its end. */
static unsigned wk_vprox_get(FILE *out, const WkCols *c, const uint32_t idx[WK_COLS], unsigned code) {
  static unsigned long long got[2473];
  const ZkFr five = zk_fr_u64(5);
  uint32_t e[ZK_LIMBS] = {0};
  ZkFr w, eta;
  unsigned i, j, k, good = 3;
  int ok, ch;
  const int root = zk_fr_root((unsigned)c->s.log_k + 2u, &w);
  for (i = 0; i < 2; i++) {
    ok = 1;
    for (k = 0; k < (i == 0 ? 2473u : 1u) && ok; k++) ok = fscanf(out, "%llu", &got[k]) == 1;
    ch = getc(out);
    ok = ok && got[0] == (i == 0 ? 0u : 9u) && got[0] == (i == 0 ? 0u : code) && (i > 0 || (ch == '\n' && root));
    for (j = 0; j < WK_COLS && ok && i == 0; j++) {
      e[0] = idx[j];
      eta = zk_fr_pow(&w, e);
      eta = zk_fr_mul(&five, &eta);
      for (k = 0; k < ZK_LIMBS && ok; k++) ok = got[1 + 8 * j + k] == eta.limb[k];
    }
    good &= ok ? 3u : ~(1u << i);
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The vquad lines (S8 U3, D278, D287): the vhead words of the native proof
   (code 0), of the proof with q2 + 1 (lig_prove_bent at {3 k}: lig_verify
   gives 12) and of the proof with q2 + x^k - 1 (at {3 k, 4 k} with {-1,
   1}: lig_verify gives 13), then a line of 10 words (a trap: the word
   count). CODE gets lig_verify of each bent proof. 1 when the bent proofs
   are built; else 4 lines "vquad 0" (traps) and 0. */
static int wk_vquad_lines(FILE *in, const WkCols *c, unsigned code[2]) {
  const uint32_t k = 1u << c->s.log_k;
  const uint32_t at[2] = {3u * k, 4u * k};
  const ZkFr one = zk_fr_u64(1);
  const ZkFr zero = zk_fr_u64(0);
  const ZkFr pair[2] = {zk_fr_sub(&zero, &one), one};
  const LigBend b[2] = {{at, &one, 1, NULL}, {at, pair, 2, NULL}};
  const Fixture *f = &c->f;
  LigProof q[2] = {{NULL, 0}, {NULL, 0}};
  int ok = c->ok;
  unsigned i;
  for (i = 0; i < 2 && ok; i++) ok = lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &b[i], &q[i]) == LIG_OK;
  if (ok) {
    for (i = 0; i < 2; i++)
      code[i] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, q[i].byte, q[i].count);
    wk_vhead_put(in, "vquad", c, c->p.byte, c->p.count);
    for (i = 0; i < 2; i++) wk_vhead_put(in, "vquad", c, q[i].byte, q[i].count);
    fputs("\nvquad 0 1 2 3 4 5 6 7 8 9", in);
  } else
    fputs("\nvquad 0\nvquad 0\nvquad 0\nvquad 0", in);
  for (i = 0; i < 2; i++) lig_proof_free(&q[i]);
  return ok;
}

/* The vquad out lines (D278: 1 word, the code): bit i when line i is the
   one word want[i] (0, 12, 13) and, for i above 0, CODE[i - 1]. Each line
   is read to its end. */
static unsigned wk_vquad_get(FILE *out, const unsigned code[2]) {
  static const unsigned want[3] = {0u, 12u, 13u};
  unsigned long long got = 0;
  unsigned i, good = 0;
  int ok, ch;
  for (i = 0; i < 3; i++) {
    ok = fscanf(out, "%llu", &got) == 1;
    ch = getc(out);
    ok = ok && ch == '\n' && got == want[i] && (i == 0 || got == code[i - 1]);
    good |= ok ? 1u << i : 0u;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The vlsum lines (S8 U3, D278, D287 bend_rows): the vhead words of the
   native proof (code 0) and of the 5 bent proofs of bend_rows: q1[0] + 1
   (at {k}), q1[k] + 1 (at {2 k}) and m1[0] + 1 (lig_verify gives 10), q1[1]
   + 1 (at {k + 1}) and q1 + x^k - 1 (at {k, 2 k} with {-1, 1}: lig_verify
   gives 11); then a line of 10 words (a trap: the word count). CODE gets
   lig_verify of each bent proof. 1 when the bent proofs are built; else 7
   lines "vlsum 0" (traps) and 0. */
static int wk_vlsum_lines(FILE *in, const WkCols *c, unsigned code[5]) {
  const uint32_t k = 1u << c->s.log_k;
  const uint32_t at[5] = {k, 2u * k, k + 1u, k, 2u * k};
  const ZkFr one = zk_fr_u64(1);
  const ZkFr zero = zk_fr_u64(0);
  const ZkFr pair[2] = {zk_fr_sub(&zero, &one), one};
  const LigBend b[5] = {{&at[0], &one, 1, NULL}, {&at[1], &one, 1, NULL}, {NULL, NULL, 0, &one},
                        {&at[2], &one, 1, NULL}, {&at[3], pair, 2, NULL}};
  const Fixture *f = &c->f;
  LigProof q[5] = {{NULL, 0}, {NULL, 0}, {NULL, 0}, {NULL, 0}, {NULL, 0}};
  int ok = c->ok;
  unsigned i;
  for (i = 0; i < 5 && ok; i++) ok = lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &b[i], &q[i]) == LIG_OK;
  if (ok) {
    for (i = 0; i < 5; i++)
      code[i] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, q[i].byte, q[i].count);
    wk_vhead_put(in, "vlsum", c, c->p.byte, c->p.count);
    for (i = 0; i < 5; i++) wk_vhead_put(in, "vlsum", c, q[i].byte, q[i].count);
    fputs("\nvlsum 0 1 2 3 4 5 6 7 8 9", in);
  } else
    fputs("\nvlsum 0\nvlsum 0\nvlsum 0\nvlsum 0\nvlsum 0\nvlsum 0\nvlsum 0", in);
  for (i = 0; i < 5; i++) lig_proof_free(&q[i]);
  return ok;
}

/* The vlsum out lines (D278: 1 word, the code): bit i when line i is the
   one word want[i] (0, 10, 10, 10, 11, 11) and, for i above 0, CODE[i - 1].
   Each line is read to its end. */
static unsigned wk_vlsum_get(FILE *out, const unsigned code[5]) {
  static const unsigned want[6] = {0u, 10u, 10u, 10u, 11u, 11u};
  unsigned long long got = 0;
  unsigned i, good = 0;
  int ok, ch;
  for (i = 0; i < 6; i++) {
    ok = fscanf(out, "%llu", &got) == 1;
    ch = getc(out);
    ok = ok && ch == '\n' && got == want[i] && (i == 0 || got == code[i - 1]);
    good |= ok ? 1u << i : 0u;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* The verify lines (S8 U3, D278, D292): the vhead words of the native
   proof (code 0) and of 7 refused proofs, one for each code of verify_run:
   the bytes of vhead line 1 (7), the bytes of vhead line 8 (8), q0 + 1 (9),
   q1[0] + 1 (10), q1[1] + 1 (11), q2 + 1 (12) and q2 + x^k - 1 (13); then a
   line of 10 words (a trap: the word count). WANT is the layout of
   wk_parse_lines. CODE gets lig_verify of each proof. 1 when the proofs are
   built; else 9 lines "verify 0" (traps) and 0. */
static int wk_verify_lines(FILE *in, const WkCols *c, const uint64_t want[6], unsigned code[8]) {
  const uint32_t k = 1u << c->s.log_k;
  const uint32_t at[5] = {0u, k, k + 1u, 3u * k, 4u * k};
  const ZkFr one = zk_fr_u64(1);
  const ZkFr zero = zk_fr_u64(0);
  const ZkFr pair[2] = {zk_fr_sub(&zero, &one), one};
  const LigBend b[5] = {{&at[0], &one, 1, NULL}, {&at[1], &one, 1, NULL}, {&at[2], &one, 1, NULL},
                        {&at[3], &one, 1, NULL}, {&at[3], pair, 2, NULL}};
  const Fixture *f = &c->f;
  LigProof q[5] = {{NULL, 0}, {NULL, 0}, {NULL, 0}, {NULL, 0}, {NULL, 0}};
  uint8_t *buf = c->ok && want[0] == 0 ? calloc(c->p.count + 40, 1) : NULL;
  size_t n = 0;
  int ok = buf != NULL;
  unsigned i;
  for (i = 0; i < 5 && ok; i++) ok = lig_prove_bent(&f->c, &f->w, SEED_A, NULL, 0, &b[i], &q[i]) == LIG_OK;
  if (ok) {
    code[0] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, c->p.byte, c->p.count);
    wk_vhead_put(in, "verify", c, c->p.byte, c->p.count);
    for (i = 1; i < 3; i++) {
      wk_parse_case(c, want, i == 1 ? 1u : 0u, buf, &n);
      if (i == 2) buf[want[4]] = (uint8_t)(buf[want[4]] ^ 1u);
      code[i] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, buf, n);
      wk_vhead_put(in, "verify", c, buf, n);
    }
    for (i = 0; i < 5; i++) {
      code[i + 3] = (unsigned)lig_verify(&f->c, f->input, f->c.inputs, f->output, f->c.outputs, q[i].byte, q[i].count);
      wk_vhead_put(in, "verify", c, q[i].byte, q[i].count);
    }
    fputs("\nverify 0 1 2 3 4 5 6 7 8 9", in);
  } else
    fputs("\nverify 0\nverify 0\nverify 0\nverify 0\nverify 0\nverify 0\nverify 0\nverify 0\nverify 0", in);
  for (i = 0; i < 5; i++) lig_proof_free(&q[i]);
  free(buf);
  return ok;
}

/* The verify out lines (D278: 1 word, the code): bit i when line i is the
   one word want[i] (0, 7, 8, 9, 10, 11, 12, 13) and CODE[i]. Each line is
   read to its end. */
static unsigned wk_verify_get(FILE *out, const unsigned code[8]) {
  static const unsigned want[8] = {0u, 7u, 8u, 9u, 10u, 11u, 12u, 13u};
  unsigned long long got = 0;
  unsigned i, good = 0;
  int ok, ch;
  for (i = 0; i < 8; i++) {
    ok = fscanf(out, "%llu", &got) == 1;
    ch = getc(out);
    ok = ok && ch == '\n' && got == want[i] && got == code[i];
    good |= ok ? 1u << i : 0u;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

static void wk_cols_free(WkCols *c) {
  lig_view_free(&c->v);
  lig_proof_free(&c->p);
  zk_free(&c->f.c);
}

/* Reads the out line of the fscols entry: 317 words, seed2 (8 words, low
   byte first), then the 309 idx words. Bit 0 (fsidx) when idx =
   lig_columns(seed2); bit 1 (fscols) when zk_merkle_check opens the proof
   root at lig_columns(seed2), the native idx (bit 1 does not use the kernel
   idx): the leaves of the rows + 4 elements of each column from byte P_Q +
   5 k P_FR, the hash count (u32) after the columns, then the hashes. 0
   when the line is not exactly 317 words. The line is read to its end in
   each case. */
static unsigned wk_fscols_get(FILE *out, const WkCols *c) {
  static unsigned long long got[WK_COLS];
  static uint32_t nat[WK_COLS];
  static uint8_t leaf[WK_COLS * ZK_MERKLE_BYTES];
  unsigned long long w;
  uint8_t seed2[64] = {0};
  size_t rows = (size_t)c->s.rows + 4u, col = P_Q + (size_t)c->s.k * 5u * P_FR;
  size_t cnt = col + (size_t)WK_COLS * rows * P_FR, hashes, i, m;
  ZkFr *e;
  unsigned k, j, good;
  int ok = 1, ch;
  for (k = 0; k < 8u + WK_COLS && ok; k++) {
    ok = fscanf(out, "%llu", &w) == 1;
    for (j = 0; j < 8 && ok && k < 8; j++) seed2[8 * k + j] = (uint8_t)(w >> (8 * j));
    if (ok && k >= 8) got[k - 8] = w;
  }
  ch = getc(out);
  ok = ok && ch == '\n' && c->ok && lig_columns(seed2, &c->s, nat) == LIG_OK;
  while (ch != '\n' && ch != EOF) ch = getc(out);
  good = ok ? 1u : 0u;
  for (i = 0; i < WK_COLS && ok; i++) good = got[i] == nat[i] ? good : 0u;
  e = ok && cnt + 4u <= c->p.count ? malloc(rows * sizeof *e) : NULL;
  hashes = e != NULL ? wk_u32(c->p.byte + cnt) : 0u;
  ok = e != NULL && cnt + 4u + hashes * ZK_MERKLE_BYTES <= c->p.count;
  for (i = 0; i < WK_COLS && ok; i++) {
    for (m = 0; m < rows; m++) wk_fr_bytes(c->p.byte + col + (i * rows + m) * P_FR, &e[m]);
    zk_merkle_leaf(e, rows, leaf + i * ZK_MERKLE_BYTES);
  }
  ok = ok && zk_merkle_check(c->p.byte + P_ROOT, c->s.log_k + 2u, nat, WK_COLS, leaf, c->p.byte + cnt + 4u,
                             hashes) == 1;
  free(e);
  return ok ? good | 2u : good;
}

/* The gopenksk fixture (S8 U3, D295): the file of `make lig-fixture` (build/ligzk
   fixture, the first accepted lig row of gopen with keys 0; the format is in
   lig_fix_write of test/zktool.c). */
#define WK_FIX_PATH "test/lig-gopenksk.txt"

/* Reads the 4 words of the element E (the low word first, 2 limbs in each
   word, the low limb first). 1 when the 4 words are read. */
static int wk_fix_fr(FILE *f, ZkFr *e) {
  unsigned long long u = 0;
  unsigned j;
  int ok = 1;
  for (j = 0; j < 4 && ok; j++) {
    ok = fscanf(f, "%llu", &u) == 1;
    e->limb[2 * j] = (uint32_t)(u & 0xffffffffu);
    e->limb[2 * j + 1] = (uint32_t)(u >> 32);
  }
  return ok;
}

/* Reads WK_FIX_PATH into Z (zk_init, the counts and the code words), IN and
   OUT (calloc) and the proof bytes P (malloc). 1 when the file is read to its
   "end" row; else 0. Z is set by zk_init in each case; the caller frees Z, IN,
   OUT and P. */
static int wk_fix_read(ZkCircuit *z, ZkFr **in, ZkFr **out, LigProof *p) {
  FILE *f = fopen(WK_FIX_PATH, "r");
  unsigned inputs = 0, weights = 0, outputs = 0, vals = 0, instrs = 0, word = 0, byte = 0;
  unsigned long count = 0, bytes = 0, i;
  char tag[8] = {0};
  int ok = f != NULL && fscanf(f, " lig fixture 1 gopenksk circuit %u %u %u %u %u %lu", &inputs, &weights, &outputs,
                               &vals, &instrs, &count) == 6;
  zk_init(z, ok ? inputs : 0u, ok ? weights : 0u, ok ? outputs : 0u);
  ok = ok && z->err == ZK_OK && count < (1ul << 26);
  z->code.word = ok ? calloc(count + 1, sizeof(uint32_t)) : NULL;
  ok = ok && z->code.word != NULL;
  for (i = 0; i < count && ok; i++) {
    ok = fscanf(f, "%u", &word) == 1;
    z->code.word[i] = word;
  }
  if (ok) {
    z->code.count = count;
    z->code.cap = count + 1;
    z->vals = vals;
    z->instrs = instrs;
  }
  *in = ok ? calloc((size_t)inputs + 1, sizeof(ZkFr)) : NULL;
  *out = ok ? calloc((size_t)outputs + 1, sizeof(ZkFr)) : NULL;
  ok = ok && *in != NULL && *out != NULL && fscanf(f, "%7s", tag) == 1 && strcmp(tag, "input") == 0;
  for (i = 0; i < inputs && ok; i++) ok = wk_fix_fr(f, &(*in)[i]);
  ok = ok && fscanf(f, "%7s", tag) == 1 && strcmp(tag, "output") == 0;
  for (i = 0; i < outputs && ok; i++) ok = wk_fix_fr(f, &(*out)[i]);
  ok = ok && fscanf(f, "%7s %lu", tag, &bytes) == 2 && strcmp(tag, "proof") == 0 && bytes < (1ul << 26);
  p->byte = ok ? malloc(bytes + 1) : NULL;
  ok = ok && p->byte != NULL;
  for (i = 0; i < bytes && ok; i++) {
    ok = fscanf(f, "%2x", &byte) == 1;
    p->byte[i] = (uint8_t)byte;
  }
  p->count = ok ? bytes : 0;
  ok = ok && fscanf(f, "%7s", tag) == 1 && strcmp(tag, "end") == 0;
  if (f != NULL) fclose(f);
  return ok;
}

/* The 2 fixture verify lines (D295): the bytes of the fixture proof, then
   the same bytes with the low byte of the first column element (P_Q + 5 k
   P_FR) plus 1. CODE gets lig_verify of each. 1 when the file is read; else
   2 lines "verify 0" (traps) and 0. */
static int wk_fix_lines(FILE *in, unsigned code[2]) {
  ZkCircuit z;
  ZkFr *input = NULL, *output = NULL;
  LigProof p = {NULL, 0};
  LigParams s;
  size_t at = 0;
  unsigned i;
  int ok = wk_fix_read(&z, &input, &output, &p);
  memset(&s, 0, sizeof s);
  ok = ok && lig_params(&z, &s) == LIG_OK;
  at = ok ? (size_t)P_Q + 5u * ((size_t)1 << s.log_k) * (size_t)P_FR : 0u;
  ok = ok && at < p.count;
  for (i = 0; i < 2 && ok; i++) {
    if (i == 1) p.byte[at] = (uint8_t)(p.byte[at] + 1u);
    code[i] = (unsigned)lig_verify(&z, input, z.inputs, output, z.outputs, p.byte, p.count);
    wk_vhead_core(in, "verify", &z, &s, input, output, p.byte, p.count);
  }
  if (!ok) fputs("\nverify 0\nverify 0", in);
  zk_free(&z);
  free(input);
  free(output);
  lig_proof_free(&p);
  return ok;
}

/* The 2 fixture out lines (1 word, the code): bit i when line i is the one
   word want[i] (0, 8) and CODE[i]. Each line is read to its end. */
static unsigned wk_fix_get(FILE *out, const unsigned code[2]) {
  static const unsigned want[2] = {0u, 8u};
  unsigned long long got = 0;
  unsigned i, good = 0;
  int ok, ch;
  for (i = 0; i < 2; i++) {
    ok = fscanf(out, "%llu", &got) == 1;
    ch = getc(out);
    ok = ok && ch == '\n' && got == want[i] && got == code[i];
    good |= ok ? 1u << i : 0u;
    while (ch != '\n' && ch != EOF) ch = getc(out);
  }
  return good;
}

/* One call line: the entry check and the COUNT words of T, with ADD added to
   word AT (ADD 0 = the plain T) and MORE words 0 at the end. */
static void node_line(FILE *in, const uint64_t *t, size_t count, size_t at, uint64_t add, unsigned more) {
  size_t i;
  fputs("check", in);
  for (i = 0; i < count; i++) fprintf(in, " %llu", (unsigned long long)(t[i] + (i == at ? add : 0u)));
  for (i = 0; i < more; i++) fputs(" 0", in);
  fputs("\n", in);
}

/* 1 when the next line of OUT is the 6 words CODE, INDEX and H; else the
   line FAIL node R<K> with the words that came. */
static int node_want(FILE *out, unsigned k, uint64_t code, uint64_t index, const uint64_t h[4]) {
  char line[256];
  unsigned long long g[6] = {0, 0, 0, 0, 0, 0};
  int ok = fgets(line, sizeof line, out) != NULL &&
           sscanf(line, "%llu %llu %llu %llu %llu %llu", &g[0], &g[1], &g[2], &g[3], &g[4], &g[5]) == 6 &&
           g[0] == code && g[1] == index && g[2] == h[0] && g[3] == h[1] && g[4] == h[2] && g[5] == h[3];
  if (!ok) {
    printf("FAIL node R%u: got %llu %llu %llu %llu %llu %llu\n", k, g[0], g[1], g[2], g[3], g[4], g[5]);
    failed = 1;
  }
  return ok;
}

enum { NODE_CHECK_ROWS = 12 };

/* Fault K (1 to 8) of node_check_rows on the copy V of T (COUNT words) at
   the word X. Rows 0 and 5 add 0 at X = COUNT (row 5 also sends the word
   V[COUNT] = 0). 0 when the new signature of row 8 fails. */
static int node_fault(uint64_t *v, unsigned k, size_t x, size_t count) {
  uint64_t hn[4] = {0, 0, 0, 0};
  switch (k) {
  case 2:
    v[x] = 0;
    return 1;
  case 3:
    v[x] ^= 1u;
    return 1;
  case 4:
    v[x] = count;
    return 1;
  case 6:
    v[x] = NODE_STAGES + 1u;
    return 1;
  case 8:
  case 9:
  case 10:
  case 11:
    v[x] += 1u;
    return node_resign(v + x - (x - NODE_E1) % NODE_ENTRY, hn);
  default:
    v[x] += (k == 1 || k == 7) ? 1u : 0u;
    return 1;
  }
}

/* The 5b module rows (S8-NOTES D344): 9 calls of the check export of
   build/charter-node.wasm on the small T (U, COUNT words, PUB public words in
   each frame; H[i - 1] = the hash of entry i), before node_tr_accept_rows
   changes U. Row 0 is U. Each other row has 1 fault (Q-S8-25): 1 the first
   proof word of entry 1 plus 1 (16); 2 the proof byte count of entry 3 = 0
   (16); 3 a word of r_2 xor 1 (17); 4 m_4 = COUNT (17); 5 one more word (17
   at index 5); 6 word 0 = 6 (17 at index 1); 7 a signature word of entry 5
   plus 1 (15); 8 a link word of entry 2 plus 1, signed again (14). The model
   (node_accept) must give the planned code and index of each row. The module
   must give the code, the index and the digest: h_0 for a head fault,
   h_(i - 1) for a fault at entry i, h_5 for T and for words after the last
   segment (S8-NOTES D343 h2, h4). 1 when all rows pass. */
/* S8 U5 k3d (Q-S8-37 RULED (a)): writes N words of W (KSK words, or BSK
   doubles through memcpy) to PATH, each low byte first (the order of the
   Wasm memory), through a 64 KiB buffer; a copy of key_write of
   test/checktool.c. */
static int node_key_write(const char *path, const void *w, size_t n) {
  static unsigned char buf[65536];
  const unsigned char *src = w;
  FILE *out = fopen(path, "wb");
  uint64_t x;
  size_t i, j, k, c;
  int ok = out != NULL;
  for (i = 0; i < n && ok; i += c) {
    c = n - i < sizeof buf / 8u ? n - i : sizeof buf / 8u;
    for (j = 0; j < c; j++) {
      memcpy(&x, src + 8u * (i + j), sizeof x);
      for (k = 0; k < 8u; k++) buf[8u * j + k] = (unsigned char)(x >> (8u * k));
    }
    ok = fwrite(buf, 8u, c, out) == c;
  }
  return out != NULL && fclose(out) == 0 && ok;
}

/* S8 U5 k3d (Q-S8-37 RULED (a)): the node command of the module rows. The
   KSK and the BSK of the run (node_key_write) go in at WASM_TFHE_KSK and
   WASM_TFHE_KSK + 8 TFHE_KSK_WORDS (the `--load` form of tfhe_node_cmd of
   test/checktool.c), so the settle check of node_check has the server keys. */
static const char *node_wasm_cmd(char *cmd, size_t size, unsigned registry, const char *in, const char *out) {
  /* S8 U5 5d (Q-S8-40): `--time` writes the time of each check call (D332
     5c) to stderr, and stderr goes to OUT.time: OUT keeps 1 line per call. */
  snprintf(cmd, size,
           "node test/run-wasm.mjs --time --load %lu build/node-ksk.bin --load %lu build/node-bsk.bin "
           "--load %u build/node-registry.bin --stream-arg %u --words build/charter-node.wasm - <%s >%s 2>%s.time",
           (unsigned long)WASM_TFHE_KSK, (unsigned long)WASM_TFHE_KSK + 8ul * (unsigned long)TFHE_KSK_WORDS,
           WASM_NODE_REGISTRY, registry, in, out, out);
  return cmd;
}

static int node_check_rows(const uint64_t *u, size_t count, size_t pub, uint64_t h[NODE_STAGES][4]) {
  static const unsigned code_w[NODE_CHECK_ROWS] = {0, NODE_ROW_BIND, NODE_ROW_BIND, NODE_ROW_OP, NODE_ROW_OP,
                                                   NODE_ROW_OP, NODE_ROW_OP, NODE_ROW_FROST, NODE_ROW_LINK,
                                                   NODE_ROW_LINK, NODE_ROW_OP, NODE_ROW_BIND};
  static const unsigned index_w[NODE_CHECK_ROWS] = {0, 1, 3, 2, 4, 5, 1, 5, 2, 3, 4, 5};
  const uint64_t *const dig[NODE_CHECK_ROWS] = {h[4], node_h0, h[1], h[0], h[2], h[4],
                                                node_h0, h[3], h[0], h[1], h[2], h[3]};
  uint64_t *v = malloc((count + 1) * sizeof *v);
  size_t at[NODE_STAGES], x[NODE_CHECK_ROWS];
  FILE *in = NULL, *out = NULL;
  char rest[16], cmd[512];
  uint8_t pk[32];
  unsigned s, k, index = 0;
  int ok = v != NULL, model, pass;
  ed25519_base_mul(pk, node_sk);
  row(ed25519_scalar_canonical(node_sk) == 1 && memcmp(pk, node_pk, 32) == 0,
      "node rows: the E.1 group key is the base multiple of its scalar");
  at[0] = NODE_HEAD_AT + 1 + (size_t)u[NODE_HEAD_AT];
  for (s = 0; s + 1 < NODE_STAGES; s++)
    at[s + 1] = at[s] + 3 + (size_t)u[at[s]] + (size_t)u[at[s] + 2 + (size_t)u[at[s]]];
  x[0] = count;
  x[1] = at[0] + 1 + (size_t)u[at[0]] - node_proof_words(u + at[0] + 1, (size_t)u[at[0]]);
  x[2] = at[2] + 1;
  x[3] = at[1] + 3 + (size_t)u[at[1]] + (size_t)u[at[1] + 2 + (size_t)u[at[1]]] / 2;
  x[4] = at[3] + 2 + (size_t)u[at[3]];
  x[5] = count;
  x[6] = 0;
  x[7] = NODE_E1 + NODE_ENTRY * 4 + NODE_SIGNED;
  x[8] = NODE_E1 + NODE_ENTRY + 1;
  /* S8 U5 5d (Q-S8-40, D332 (g2)): the re-signed rows of Q-S8-17 (entry
     words: 0 = i, 1..4 = prev, 5..8 = opD, 9..12 = piD): i of entry 3
     (14 at 3), opD of entry 4 (17 at 4), piD of entry 5 (16 at 5). */
  x[9] = NODE_E1 + NODE_ENTRY * 2;
  x[10] = NODE_E1 + NODE_ENTRY * 3 + 5;
  x[11] = NODE_E1 + NODE_ENTRY * 4 + 9;
  if (ok) in = fopen("build/node-rows-in.txt", "w");
  ok = ok && in != NULL;
  model = ok;
  for (k = 0; ok && k < NODE_CHECK_ROWS; k++) {
    const size_t n = k == 5 ? count + 1 : count;
    memcpy(v, u, count * sizeof *v);
    v[count] = 0;
    model = node_fault(v, k, x[k], count) && node_accept(v, n, pub, &index) == code_w[k] && index == index_w[k] &&
            model;
    node_line(in, v, n, n, 0, 0);
  }
  if (in != NULL) ok = fclose(in) == 0 && ok;
  row(model, "node rows: the model gives the planned code and index of the 12 rows");
  ok = ok && system(node_wasm_cmd(cmd, sizeof cmd, WASM_NODE_REGISTRY, "build/node-rows-in.txt",
                                   "build/node-rows-out.txt")) == 0;
  if (ok) out = fopen("build/node-rows-out.txt", "r");
  ok = ok && out != NULL;
  row(ok, "node rows: the module, the input or node failed (build/node-rows-out.txt)");
  pass = ok && model;
  for (k = 0; ok && k < NODE_CHECK_ROWS; k++) pass = node_want(out, k + 1, code_w[k], index_w[k], dig[k]) && pass;
  if (ok) {
    ok = fgets(rest, sizeof rest, out) == NULL;
    row(ok, "node rows: no out line after the last call");
  }
  {
    /* The unchanged signed transcript and proof must fail against a host
       registry slot containing a different digest. */
    const unsigned wrong = WASM_NODE_REGISTRY + (FHE_AMD - FHE_THETA + 1u) * WASM_NODE_REGISTRY_BYTES;
    FILE *pf = fopen("build/node-registry-in.txt", "w");
    int pok = pf != NULL;
    if (pok) {
      node_line(pf, u, count, count, 0, 0);
      pok = fclose(pf) == 0;
    }
    pok = pok && system(node_wasm_cmd(cmd, sizeof cmd, wrong, "build/node-registry-in.txt",
                                     "build/node-registry-out.txt")) == 0;
    pf = pok ? fopen("build/node-registry-out.txt", "r") : NULL;
    pok = pf != NULL && node_want(pf, 1, 20, 1, node_h0);
    if (pf != NULL) fclose(pf);
    row(pok, "node registry: the signed transcript requires an approved circuit digest");
    pass = pok && pass;
  }
  {
    /* S8 U5 k3c (Q-S8-34, Q-S8-35): the heap probe. One check line of 524000
       words (n = 5, then zeros) puts OUT at 8N + 16 = 0x3FF710, so OUT +
       NODE_AT_SCR passes NODE_HEAP_END (0x400000): node_check gives
       NODE_ERR_HEAP (18) before any write, and the index word keeps z = 8N.
       The writes of check (at 8N .. 8N + 24) stay below NODE_HEAP_END. */
    FILE *pf = fopen("build/node-probe-in.txt", "w");
    unsigned long long pcode = 0, pindex = 0;
    size_t pk;
    int pok = pf != NULL && fputs("check 5", pf) >= 0;
    for (pk = 1; pok && pk < 524000; pk++) pok = fputs(" 0", pf) >= 0;
    pok = pok && fputs("\n", pf) >= 0;
    if (pf != NULL) pok = fclose(pf) == 0 && pok;
    pok = pok && system("node test/run-wasm.mjs --stream-arg 0 --words build/charter-node.wasm - "
                        "<build/node-probe-in.txt >build/node-probe-out.txt 2>&1") == 0;
    pf = pok ? fopen("build/node-probe-out.txt", "r") : NULL;
    pok = pf != NULL && fscanf(pf, "%llu %llu", &pcode, &pindex) == 2 && pcode == 18 && pindex == 8ull * 524000;
    if (pf != NULL) fclose(pf);
    row(pok, "node probe: OUT + NODE_AT_SCR above NODE_HEAP_END gives NODE_ERR_HEAP (18), z kept (k3c)");
    pass = pok && pass;
  }
  if (pass && ok) puts("node check rows: passed (12 calls: T and 11 rows with 1 fault, the keys loaded; the heap probe)");
  if (out != NULL) fclose(out);
  free(v);
  return pass && ok;
}

/* S8 U5 5a (S8-NOTES D334): the FHE part of the short transcript. r_0 = the 6
   head streams; r_i = the outputs of stage i. The word form: a block =
   TFHE_BLOCK_WORDS words, a radix = NODE_RADIX_WORDS words (block 0 first).
   NodeFhe is about 9 MiB: keep it in static storage. */
enum { NODE_RADIX_WORDS = TFHE_RADIX_BLOCKS * TFHE_BLOCK_WORDS, NODE_FHE_N = 7, NODE_PBS = 508 };

typedef struct NodeFhe {
  TfheFft fft;
  TfheKeys k;
  TfheRadixLuts rl;
  FheLuts l;
  FheEval e;
  FheCircuit c;
  TfheRadix rin[2];
  uint64_t bin[FHE_INPUTS][TFHE_BLOCK_WORDS];
  uint64_t param[FHE_INPUTS];
  uint64_t *r0, *r[NODE_STAGES];
  size_t m0, m[NODE_STAGES];
  uint64_t v[NODE_STAGES][NODE_PLAN]; /* the clear words: the inputs, then the outputs */
  unsigned pbs;
} NodeFhe;

static NodeFhe node_fhe;

/* The input map of D334 (p2): an input of a stage = the words from AT of the
   stream ENTRY (0 = the head r_0; i = the output stream r_i). */
typedef struct NodeSrc {
  unsigned entry;
  size_t at;
} NodeSrc;

static const FheKind node_kind[NODE_STAGES] = {FHE_THETA, FHE_AMD, FHE_SETTLE, FHE_CREDIT, FHE_WITHDRAW};
static const NodeSrc node_radix_src[NODE_STAGES][2] = {
    {{0, 0}, {0, NODE_RADIX_WORDS}},
    {{0, 2 * NODE_RADIX_WORDS}, {0, 3 * NODE_RADIX_WORDS}},
    {{0, 0}, {0, 0}},
    {{0, 4 * NODE_RADIX_WORDS}, {0, 5 * NODE_RADIX_WORDS}},
    {{4, 0}, {0, 0}},
};
static const NodeSrc node_block_src[NODE_STAGES][2] = {
    {{0, 0}, {0, 0}}, {{0, 0}, {0, 0}}, {{1, 0}, {0, 0}}, {{3, 0}, {3, TFHE_BLOCK_WORDS}}, {{0, 0}, {0, 0}},
};

/* The WORDS words of the source S, or NULL when they do not fit. */
static const uint64_t *node_src(const NodeFhe *g, NodeSrc s, size_t words) {
  const uint64_t *base = s.entry == 0 ? g->r0 : g->r[(s.entry - 1u) % NODE_STAGES];
  const size_t have = s.entry == 0 ? g->m0 : g->m[(s.entry - 1u) % NODE_STAGES];
  return base != NULL && s.at + words <= have ? base + s.at : NULL;
}

/* The word count of the register R: a radix or a block. */
static size_t node_out_words(FheReg r) {
  switch (r.slot) {
  case FHE_RADIX_IN:
  case FHE_RADIX_REG:
    return NODE_RADIX_WORDS;
  case FHE_BLOCK_IN:
  case FHE_BLOCK_REG:
    return TFHE_BLOCK_WORDS;
  }
  return 0;
}

/* The words of the register R after the eval, or NULL (an index out of
   range). */
static const uint64_t *node_out(const NodeFhe *g, FheReg r) {
  switch (r.slot) {
  case FHE_RADIX_IN:
    return r.index < 2 ? &g->rin[r.index].block[0][0] : NULL;
  case FHE_BLOCK_IN:
    return r.index < FHE_INPUTS ? g->bin[r.index] : NULL;
  case FHE_RADIX_REG:
    return r.index < FHE_RADIX_REGS ? &g->e.radix[r.index].block[0][0] : NULL;
  case FHE_BLOCK_REG:
    return r.index < FHE_BLOCK_REGS ? g->e.block[r.index] : NULL;
  }
  return NULL;
}

/* The clear value of the WORDS words at W: a radix decrypt or a block decode. */
static uint64_t node_clear(NodeFhe *g, const uint64_t *w, size_t words) {
  if (words != NODE_RADIX_WORDS) return tfhe_decode(tfhe_lwe_phase(w, g->k.glwe_key, TFHE_BIG_N));
  memcpy(g->rin[0].block, w, sizeof g->rin[0].block);
  return tfhe_radix_decrypt(&g->rin[0], &g->k);
}

/* Runs stage S: the inputs by the map, fhe_eval, then the output stream as
   words and the clear words g->v[S]. 0 on a fault. */
static int node_fhe_stage(NodeFhe *g, unsigned s) {
  const NodeStage *st = &node_stage[s];
  FheCircuit *c = &g->c;
  size_t at = 0, words = 0;
  unsigned i, n = 0;
  int ok = fhe_build(c, node_kind[s], NODE_FHE_N) && (uint64_t)node_kind[s] == st->kind && c->radix_ins <= 2 &&
           c->block_ins <= 2 && c->radix_ins + c->block_ins + c->params == st->ni && c->outs == st->no &&
           st->ni + st->no <= NODE_PLAN;
  if (!ok) return 0;
  for (i = 0; i < c->block_ins; i++) {
    const uint64_t *w = node_src(g, node_block_src[s][i], TFHE_BLOCK_WORDS);
    if (w == NULL) return 0;
    memcpy(g->bin[i], w, sizeof g->bin[i]);
    g->v[s][c->radix_ins + i] = node_clear(g, w, TFHE_BLOCK_WORDS);
  }
  for (i = 0; i < c->radix_ins; i++) {
    const uint64_t *w = node_src(g, node_radix_src[s][i], NODE_RADIX_WORDS);
    if (w == NULL) return 0;
    g->v[s][i] = node_clear(g, w, NODE_RADIX_WORDS);
  }
  for (i = 0; i < c->radix_ins; i++)
    memcpy(g->rin[i].block, node_src(g, node_radix_src[s][i], NODE_RADIX_WORDS), sizeof g->rin[i].block);
  n = c->radix_ins + c->block_ins;
  for (i = 0; i < c->params; i++) {
    g->param[i] = st->plan[n + i];
    g->v[s][n + i] = g->param[i];
  }
  fhe_eval(&g->e, c);
  g->pbs += g->e.pbs;
  for (i = 0; i < c->outs; i++) words += node_out_words(c->out[i]);
  g->m[s] = words;
  g->r[s] = malloc(words * sizeof *g->r[s]);
  if (g->r[s] == NULL) return 0;
  for (i = 0; i < c->outs; i++) {
    const size_t w = node_out_words(c->out[i]);
    const uint64_t *src = node_out(g, c->out[i]);
    if (src == NULL) return 0;
    memcpy(g->r[s] + at, src, w * sizeof *g->r[s]);
    at += w;
  }
  at = 0;
  for (i = 0; i < c->outs; i++) {
    const size_t w = node_out_words(c->out[i]);
    g->v[s][st->ni + i] = node_clear(g, g->r[s] + at, w);
    at += w;
  }
  return 1;
}

/* The setup (the FFT, the keys, the LUT sets), r_0 = the 6 head values under
   the key, then the 5 stages. 1 when all ran and the PBS sum is NODE_PBS. The
   caller calls node_fhe_free. */
static int node_fhe_run(NodeFhe *g) {
  static const char key_seed[TFHE_SEED_BYTES + 1] = "charter-lang S8 U5 node key 0000";
  static const char r0_seed[TFHE_SEED_BYTES + 1] = "charter-lang S8 U5 node r0 00000";
  static const uint64_t head[NODE_HEAD] = {3, 2, 4, 2, 0x00000000FFFFFFFFull, 0x123456789ABCDEF0ull};
  TfheDrbg d;
  unsigned i;
  int ok = 1;
  memset(g, 0, sizeof *g);
  tfhe_fft_init(&g->fft);
  tfhe_drbg_init(&d, (const uint8_t *)key_seed);
  if (!tfhe_keys_generate(&g->k, &g->fft, &d)) return 0;
  tfhe_radix_luts(&g->rl);
  fhe_luts(&g->l);
  g->e.f = &g->fft;
  g->e.k = &g->k;
  g->e.rl = &g->rl;
  g->e.l = &g->l;
  g->e.rin = g->rin;
  g->e.bin = (const uint64_t(*)[TFHE_BLOCK_WORDS])g->bin;
  g->e.param = g->param;
  g->m0 = (size_t)NODE_HEAD * NODE_RADIX_WORDS;
  g->r0 = malloc(g->m0 * sizeof *g->r0);
  if (g->r0 == NULL) return 0;
  tfhe_drbg_init(&d, (const uint8_t *)r0_seed);
  for (i = 0; i < NODE_HEAD; i++) {
    tfhe_radix_encrypt(&g->rin[0], &g->k, head[i], &d);
    memcpy(g->r0 + (size_t)i * NODE_RADIX_WORDS, g->rin[0].block, sizeof g->rin[0].block);
  }
  for (i = 0; i < NODE_STAGES; i++) ok = ok && node_fhe_stage(g, i);
  return ok && g->pbs == NODE_PBS;
}

static void node_fhe_free(NodeFhe *g) {
  unsigned i;
  for (i = 0; i < NODE_STAGES; i++) free(g->r[i]);
  free(g->r0);
  tfhe_keys_release(&g->k);
}

/* The accept rows of the transcript T (N words; M0 head words, M[i] words of
   r_(i + 1)): the accept (the row also needs FULL, the accept of the full
   transcript), a changed word of each r_i, a changed head word, and entry 5
   with a new opD under its old signature (15), then signed again (accepted).
   LEN = the frame lengths; FW0 = frame 1 (the frame of entry 5); H5 = the
   hash of entry 5. 1 when all rows pass. */
static int node_tr_accept_rows(uint64_t *t, size_t n, size_t pub, int full, size_t m0, const size_t m[NODE_STAGES],
                               const size_t len[2], const uint64_t *fw0, const uint64_t h5[4]) {
  static const char *const name[NODE_STAGES] = {
      "node tr: a changed word of r_1 gives 17 at entry 1", "node tr: a changed word of r_2 gives 17 at entry 2",
      "node tr: a changed word of r_3 gives 17 at entry 3", "node tr: a changed word of r_4 gives 17 at entry 4",
      "node tr: a changed word of r_5 gives 17 at entry 5"};
  const size_t head = NODE_HEAD_AT + 1 + m0 / 2;
  uint64_t *e5 = t + NODE_E1 + NODE_ENTRY * (NODE_STAGES - 1);
  uint64_t opd[4] = {0, 0, 0, 0}, hn[4] = {0, 0, 0, 0};
  size_t seg[NODE_STAGES], at = NODE_HEAD_AT + 1 + m0;
  unsigned s, j, index = 0, code;
  int ok, pass;
  for (s = 0; s < NODE_STAGES; s++) {
    seg[s] = at + 3 + len[s % 2];
    at = seg[s] + m[s];
  }
  code = node_accept(t, n, pub, &index);
  pass = full && code == 0 && index == 0;
  row(pass, "node tr: the 5 entries are accepted");
  for (s = 0; s < NODE_STAGES; s++) {
    const size_t x = seg[s] + m[s] / 2;
    t[x] ^= 1u;
    code = node_accept(t, n, pub, &index);
    t[x] ^= 1u;
    ok = code == NODE_ROW_OP && index == s + 1u;
    row(ok, name[s]);
    pass &= ok;
  }
  t[head] ^= 1u;
  code = node_accept(t, n, pub, &index);
  t[head] ^= 1u;
  ok = code == NODE_ROW_OP && index == 1;
  row(ok, "node tr: a changed head word gives 17 at entry 1");
  pass &= ok;
  t[seg[NODE_STAGES - 1]] ^= 1u;
  ok = node_opd(opd, node_stage[NODE_STAGES - 1].kind, pub, fw0 + NODE_PUB_AT, m[NODE_STAGES - 1],
                t + seg[NODE_STAGES - 1], 0, t + NODE_HEAD_AT + 1);
  for (j = 0; j < 4; j++) e5[5 + j] = opd[j];
  code = node_accept(t, n, pub, &index);
  ok = ok && code == NODE_ROW_FROST && index == NODE_STAGES;
  ok = node_resign(e5, hn) && ok;
  code = node_accept(t, n, pub, &index);
  ok = ok && code == 0 && index == 0 && memcmp(hn, h5, sizeof hn) != 0;
  row(ok, "node tr: an entry signed again is accepted and its old signature gives 15");
  return pass && ok;
}

enum { NODE_TR_SMALL = 8 };

/* S8 U5 k3d (Q-S8-37, Q-S8-38 RULED (a)): probe 2. The small transcript of
   node_tr_small_rows again (sizes M), with one word of r_3 xor 1;
   node_transcript5 makes opD, the signatures and the chain again, so each
   entry is accepted. The settle out word differs from its r_3 word: node_check
   gives NODE_ERR_FHE (19) at the index NODE_FHE_STAGE (3). The module loads
   the key files of node_tr_small_rows (node_wasm_cmd). */
static int node_fhe_probe(const size_t len[2], const uint64_t *const frame[2], size_t pub, const NodeFhe *g,
                          size_t m[NODE_STAGES], const uint64_t *const r[NODE_STAGES]) {
  uint64_t h[NODE_STAGES][4];
  const uint64_t *rp[NODE_STAGES];
  uint64_t *r3 = malloc(m[2] * sizeof *r3), *u = NULL;
  char cmd[512];
  unsigned long long pcode = 0, pindex = 0;
  size_t count = 0;
  unsigned s;
  FILE *pf;
  int pok;
  for (s = 0; s < NODE_STAGES; s++) rp[s] = r[s];
  if (r3 != NULL) {
    memcpy(r3, r[2], m[2] * sizeof *r3);
    r3[m[2] / 2] ^= 1u;
    rp[2] = r3;
    u = node_transcript5(len, frame, pub, NODE_TR_SMALL, g->r0, m, rp, &count, h);
  }
  pf = u != NULL ? fopen("build/node-probe2-in.txt", "w") : NULL;
  pok = pf != NULL;
  if (pok) node_line(pf, u, count, count, 0, 0);
  if (pf != NULL) pok = fclose(pf) == 0 && pok;
  pok = pok && system(node_wasm_cmd(cmd, sizeof cmd, WASM_NODE_REGISTRY, "build/node-probe2-in.txt",
                                    "build/node-probe2-out.txt")) == 0;
  pf = pok ? fopen("build/node-probe2-out.txt", "r") : NULL;
  pok = pf != NULL && fscanf(pf, "%llu %llu", &pcode, &pindex) == 2 && pcode == 19 && pindex == 3;
  if (pf != NULL) fclose(pf);
  free(r3);
  free(u);
  row(pok, "node probe 2: a changed word of r_3 gives NODE_ERR_FHE (19) at the settle stage 3 (k3d)");
  return pok;
}

/* The accept rows of 5a (D337) and the module rows of 5b (D344): 1 accept
   pass of the transcript T (N words) of G, then node_check_rows and the rows
   of node_tr_accept_rows on a small transcript (the same
   2 frames, the first NODE_TR_SMALL words of the head and of each r_i, but
   TFHE_BLOCK_WORDS words of r_1 and all of r_3, k3d). One
   pass of T is about 15 s of Poseidon2 and the rows make 9 passes (D336). 1
   when all rows pass. */
static int node_tr_small_rows(const uint64_t *t, size_t n, size_t pub, const NodeFhe *g, const size_t len[2],
                              const uint64_t *const frame[2], const uint64_t *const r[NODE_STAGES]) {
  uint64_t h[NODE_STAGES][4];
  size_t m[NODE_STAGES], count = 0;
  uint64_t *u;
  unsigned s, index = 0;
  int ok = g->m0 >= NODE_TR_SMALL, full, wasm, keys;
  /* S8 U5 k3d (Q-S8-38 RULED (a)): r_1 gets n = TFHE_BLOCK_WORDS words (the
     block input of the settle check, the D334 map) and r_3 gets M words, all
     the settle outputs: g->m[2] is the sum of the out word counts of
     FHE_SETTLE, as M of node_fhe_settle (src/wasm.c). Stages 2, 4 and 5 keep
     NODE_TR_SMALL words. */
  for (s = 0; s < NODE_STAGES; s++) m[s] = NODE_TR_SMALL;
  m[0] = TFHE_BLOCK_WORDS;
  m[2] = g->m[2];
  for (s = 0; s < NODE_STAGES; s++) ok = ok && g->m[s] >= m[s];
  u = ok ? node_transcript5(len, frame, pub, NODE_TR_SMALL, g->r0, m, r, &count, h) : NULL;
  if (u == NULL) {
    row(0, "node tr: the small transcript is built");
    return 0;
  }
  full = node_accept(t, n, pub, &index) == 0 && index == 0;
  /* S8 U5 k3d (Q-S8-37 RULED (a)): the module rows load the KSK and the BSK
     of the run (g->k); probe 2 runs after the rows, then the 2 key files go. */
  keys = node_key_write("build/node-ksk.bin", g->k.ksk, TFHE_KSK_WORDS) &&
         node_key_write("build/node-bsk.bin", g->k.bsk_fourier, TFHE_BSK_FOURIER_DOUBLES);
  row(keys, "node rows: the KSK and the BSK of the run are written (build/node-ksk.bin, build/node-bsk.bin)");
  wasm = keys && node_check_rows(u, count, pub, h);
  wasm = keys && node_fhe_probe(len, frame, pub, g, m, r) && wasm;
  remove("build/node-ksk.bin");
  remove("build/node-bsk.bin");
  ok = node_tr_accept_rows(u, count, pub, full, NODE_TR_SMALL, m, len, frame[0], h[NODE_STAGES - 1]) && wasm;
  free(u);
  return ok;
}

/* The 5a rows (D334 (e6)): the FHE run, the g1 compare of each entry, then the
   short transcript from the 2 fixture frames and its accept rows. No module
   call. */
static void node_tr_rows(const WkCols *c) {
  static const char *const g1_name[NODE_STAGES] = {"node tr g1 theta", "node tr g1 amd", "node tr g1 settle",
                                                   "node tr g1 credit", "node tr g1 withdraw"};
  const Fixture *f = &c->f;
  const size_t pub = 4 * ((size_t)f->c.inputs + (size_t)f->c.outputs);
  NodeFhe *g = &node_fhe;
  LigProof p2;
  uint8_t *b[2] = {NULL, NULL};
  uint64_t *fw[2] = {NULL, NULL}, *t = NULL;
  const uint64_t *frame[2], *r[NODE_STAGES];
  uint64_t h[NODE_STAGES][4];
  size_t len[2] = {0, 0}, nb[2] = {0, 0}, n = 0, i;
  unsigned s, k;
  int ok, pass, built;
  uint8_t digest[SHA512_BYTES];
  uint64_t registry[FHE_AMD - FHE_THETA + 2][WASM_NODE_REGISTRY_BYTES / 8];
  memset(&p2, 0, sizeof p2);
  memset(h, 0, sizeof h);
  ok = node_fhe_run(g);
  row(ok, "node tr: the FHE setup and the 5 stages ran (508 PBS)");
  pass = ok;
  for (s = 0; s < NODE_STAGES; s++) {
    const int g1 = ok && node_g1(s, g->v[s]);
    row(g1, g1_name[s]);
    pass &= g1;
    r[s] = g->r[s];
  }
  built = ok && c->ok && lig_prove(&f->c, &f->w, SEED_B, &p2) == LIG_OK;
  nb[0] = built ? c->p.count : 0;
  nb[1] = built ? p2.count : 0;
  for (k = 0; k < 2 && built; k++) {
    len[k] = wk_vhead_count(&f->c, nb[k]);
    b[k] = calloc(nb[k] + 40, 1);
    fw[k] = malloc((len[k] + 1) * sizeof *fw[k]);
    frame[k] = fw[k];
  }
  built = built && b[0] != NULL && b[1] != NULL && fw[0] != NULL && fw[1] != NULL;
  if (built) {
    memcpy(b[0], c->p.byte, nb[0]);
    memcpy(b[1], p2.byte, nb[1]);
    for (k = 0; k < 2; k++)
      for (i = 0; i < len[k]; i++) fw[k][i] = wk_vhead_word(&f->c, &c->s, f->input, f->output, b[k], nb[k], i);
    t = node_transcript5(len, frame, pub, g->m0, g->r0, g->m, r, &n, h);
  }
  built = built && t != NULL;
  row(built, "node tr: the 2 frames and the transcript of 5 entries are built");
  if (built) {
    lig_circuit_digest(&f->c, digest);
    for (i = 0; i < sizeof registry / sizeof registry[0]; i++) {
      for (s = 0; s < 8; s++) registry[i][s] = fw[0][s + 1];
      for (s = 0; s < 8; s++) registry[i][s + 8] = wk_parse_word(digest + 8u * s);
    }
    /* This slot lets the refusal row exercise digest comparison with the
       same valid geometry as the approved registry. */
    registry[FHE_AMD - FHE_THETA + 1][8] ^= 1;
  }
  ok = built && node_key_write("build/node-registry.bin", registry, sizeof registry / 8);
  row(ok, "node registry: the host supplies the fixture circuit digest for each kind");
  pass = pass && built && ok && node_tr_small_rows(t, n, pub, g, len, frame, r);
  remove("build/node-registry.bin");
  if (pass) puts("node transcript rows: passed (5 entries)");
  free(t);
  free(fw[0]);
  free(fw[1]);
  free(b[0]);
  free(b[1]);
  lig_proof_free(&p2);
  node_fhe_free(g);
}

/* The wasm kernel rows (S8 U1, D169): the Ligero kernel test module
   build/lig-kernel.wasm (src/wasm.c through `build/checktool --lig-kernel`)
   against the C of fr.c. build/lig-kernel-in.txt gets one line for each
   call, test/run-wasm.mjs runs one time (the stdin form) and
   build/lig-kernel-out.txt has one line for each call.
   frsub: 0 - 1 = r - 1 (the limbs are in the row), the 49 pairs of the 7
   samples of fr_rows against zk_fr_sub (a - a = 0), and a call with 3 words
   (a trap). mleaf and mnode (S8 U2, D209): 0, 1, 3 and 17 samples against
   zk_merkle_leaf, 4 pairs of leaf hashes against zk_merkle_node (the last one
   with mode 1: out = left), each hash made when its call line is written,
   and 3 calls with a bad word count (traps). mcheck: the 16 lines of
   wk_check_lines against zk_merkle_check, and one call with 8 words (a
   trap). fsroot: the 2 lines of wk_fsroot_lines (the digest and the root
   seed of one proof, then a call with 11 words, a trap). fscols (D246):
   the 2 lines of wk_fscols_lines (seed2 and the 309 idx of one proof, then
   a call with 9 words, a trap). fsch (D251): the 49 lines of wk_fsch_lines
   (48 seed, dom and at lines against lig_challenge, then a call with 9
   words, a trap). parse (D258): the 10 lines of wk_parse_lines (8 cases
   of the fscols proof against the native layout and lig_verify, then 2
   traps). verify fixture (D295): the 2 lines of wk_fix_lines (the proof of
   test/lig-gopenksk.txt, then the same bytes with a column byte + 1) against
   lig_verify. */
static void wasm_kernel_rows(void) {
  static const ZkFr m1 = {{0xf0000000u, 0x43e1f593u, 0x79b97091u, 0x2833e848u, 0x8181585du, 0xb85045b6u, 0xe131a029u,
                           0x30644e72u}};
  const ZkFr zero = zk_fr_u64(0), one = zk_fr_u64(1);
  ZkFr sample[7], got;
  FILE *in = fopen("build/lig-kernel-in.txt", "w"), *out = NULL;
  char trap[16];
  static int (*const ntt_c[4])(ZkFr *, unsigned) = {zk_ntt, zk_intt, zk_coset_ntt, zk_coset_intt};
  const uint64_t mix_keep = mix_state;
  unsigned i, j, mode, log, bad = 0, bad_mode[4] = {0, 0, 0, 0};
  int ok = in != NULL, fixed, pairs, traps, ok_inv, ok_inv0, ok_root, ok_root01, ok_root29, ok_ntt_traps, end;
  int mleaf_ok, mnode_ok, mleaf_trap, mnode_trap;
  int check_built = 0, check_want[16] = {0}, mcheck_ok, mcheck_bad, mcheck_trap;
  int fsr_built = 0, fsr_dig, fsr_seed, fsr_trap;
  unsigned fsr_got;
  uint8_t fsr_dig_want[64] = {0}, fsr_seed_want[LIG_ROOT_SEED_BYTES] = {0};
  WkCols fsc = wk_cols_none;
  int fsc_built = 0, fsc_idx, fsc_seed2, fsc_trap;
  unsigned fsc_got;
  uint8_t fch_seed[3][64] = {{0}};
  int fch_ok = 0, fch_trap = 0;
  uint64_t prs_want[6] = {0};
  int prs_ok = 0, prs_ref = 0, prs_vfy = 0, prs_trap = 0;
  unsigned vhd_code[WK_VHEAD] = {0}, vhd_got = 0;
  int vhd_vfy = 0, vhd_nat = 0, vhd_fmt = 0, vhd_mrk = 0, vhd_trap = 0;
  uint32_t vpx_idx[WK_COLS] = {0};
  unsigned vpx_code = 0, vpx_got = 0;
  int fpw_ok = 0, fpw_trap = 0, vpx_vfy = 0, vpx_nat = 0, vpx_bent = 0, vpx_trap = 0;
  unsigned vqd_code[2] = {0, 0}, vqd_got = 0;
  int vqd_vfy = 0, vqd_nat = 0, vqd_zero = 0, vqd_quad = 0, vqd_trap = 0;
  unsigned vls_code[5] = {0, 0, 0, 0, 0}, vls_got = 0;
  int vls_vfy = 0, vls_nat = 0, vls_k = 0, vls_2k = 0, vls_m1 = 0, vls_k1 = 0, vls_pair = 0, vls_trap = 0;
  unsigned vfy_code[8] = {0, 0, 0, 0, 0, 0, 0, 0}, vfy_got = 0;
  int vfy_built = 0, vfy_0 = 0, vfy_7 = 0, vfy_8 = 0, vfy_9 = 0, vfy_trap = 0;
  int vfy_10 = 0, vfy_11 = 0, vfy_12 = 0, vfy_13 = 0;
  unsigned fix_code[2] = {0, 0}, fix_got = 0;
  int fix_built = 0, fix_0 = 0, fix_8 = 0;
  static const unsigned leaf_count[4] = {0, 1, 3, 17};
  uint8_t leaf_want[4][ZK_MERKLE_BYTES] = {{0}}, node_want[4][ZK_MERKLE_BYTES] = {{0}};
  uint8_t left[ZK_MERKLE_BYTES], right[ZK_MERKLE_BYTES];
  sample[0] = one;
  sample[1] = zk_fr_u64(2);
  sample[2] = zk_fr_u64(5);
  sample[3] = zk_fr_u64(0x123456789abcdefu);
  sample[4] = m1;
  zk_fr_root(28, &sample[5]);
  sample[6] = zk_fr_sub(&m1, &sample[3]);
  if (ok) {
    fputs("frsub", in);
    wk_put(in, &zero);
    wk_put(in, &one);
    for (i = 0; i < 7; i++)
      for (j = 0; j < 7; j++) {
        fputs("\nfrsub", in);
        wk_put(in, &sample[i]);
        wk_put(in, &sample[j]);
      }
    fputs("\nfrsub 1 2 3", in);
    for (i = 0; i < 7; i++) {
      fputs("\nfrinv", in);
      wk_put(in, &sample[i]);
    }
    fputs("\nfrinv", in);
    wk_put(in, &zero);
    for (i = 0; i <= ZK_FR_TWO_ADICITY + 1u; i++) fprintf(in, "\nfrroot %u", i);
    for (mode = 0; mode < 4; mode++)
      for (log = 0; log <= 6; log++) {
        wk_fill(log);
        wk_ntt_put(in, mode, log);
      }
    for (mode = 0; mode < 4; mode++) {
      wk_fill(WK_BIG);
      wk_ntt_put(in, mode, WK_BIG);
    }
    fputs("\nfrntt 4 0 1 2 3 4\nfrntt 0 1 1 2 3 4\nfrntt 0 29 1 2 3 4", in);
    for (i = 0; i < 4; i++) {
      fprintf(in, "\nmleaf %u", leaf_count[i]);
      for (j = 0; j < leaf_count[i]; j++) {
        wk_a[j] = fr_sample();
        wk_put(in, &wk_a[j]);
      }
      zk_merkle_leaf(wk_a, leaf_count[i], leaf_want[i]);
    }
    for (i = 0; i < 4; i++) {
      wk_a[0] = fr_sample();
      wk_a[1] = fr_sample();
      zk_merkle_leaf(wk_a, 1, left);
      zk_merkle_leaf(wk_a + 1, 1, right);
      fputs("\nmnode", in);
      wk_hash_put(in, left);
      wk_hash_put(in, right);
      fprintf(in, " %u", i == 3 ? 1u : 0u);
      zk_merkle_node(left, right, node_want[i]);
    }
    fputs("\nmleaf\nmleaf 2 1 2 3 4\nmnode 1 2 3 4 5 6 7 8", in);
    check_built = wk_check_lines(in, check_want);
    fputs("\nmcheck 0 1 0 1 2 3 4 5", in);
    fsr_built = wk_fsroot_lines(in, fsr_dig_want, fsr_seed_want);
    fsc_built = wk_fscols_lines(in, &fsc);
    fch_ok = wk_fsch_lines(in, &fsc, fch_seed);
    prs_vfy = wk_parse_lines(in, &fsc, prs_want);
    vhd_vfy = wk_vhead_lines(in, &fsc, prs_want, vhd_code);
    wk_frpow_lines(in, sample);
    vpx_vfy = wk_vprox_lines(in, &fsc, &vpx_code);
    vqd_vfy = wk_vquad_lines(in, &fsc, vqd_code);
    vls_vfy = wk_vlsum_lines(in, &fsc, vls_code);
    vfy_built = wk_verify_lines(in, &fsc, prs_want, vfy_code);
    fix_built = wk_fix_lines(in, fix_code);
    mix_state = mix_keep;
    fputs("\n", in);
  }
  ok = ok && fclose(in) == 0 &&
       system("node test/run-wasm.mjs --words build/lig-kernel.wasm - <build/lig-kernel-in.txt "
              ">build/lig-kernel-out.txt 2>&1") == 0;
  if (ok) out = fopen("build/lig-kernel-out.txt", "r");
  ok = ok && out != NULL;
  row(ok, "wasm kernel: the module, the input or node failed (build/lig-kernel-out.txt)");
  if (ok) {
    fixed = wk_get(out, &got) && fr_eq(&got, &m1);
    for (i = 0; i < 7; i++)
      for (j = 0; j < 7; j++) {
        ZkFr want = zk_fr_sub(&sample[i], &sample[j]);
        if (!(wk_get(out, &got) && fr_eq(&got, &want) && (i != j || fr_is(&got, 0)))) bad++;
      }
    pairs = bad == 0;
    traps = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    for (i = 0, bad = 0; i < 7; i++) {
      ZkFr want;
      if (!(zk_fr_inv(&sample[i], &want) && wk_get(out, &got) && fr_eq(&got, &want))) bad++;
    }
    ok_inv = bad == 0;
    ok_inv0 = wk_get(out, &got) && fr_is(&got, 0);
    for (i = 0, bad = 0, ok_root01 = 1; i <= ZK_FR_TWO_ADICITY; i++) {
      ZkFr want;
      if (!(zk_fr_root(i, &want) && wk_get(out, &got) && fr_eq(&got, &want))) bad++;
      if (i == 0) ok_root01 = ok_root01 && fr_is(&got, 1);
      if (i == 1) ok_root01 = ok_root01 && fr_eq(&got, &m1);
    }
    ok_root = bad == 0;
    ok_root29 = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    for (mode = 0; mode < 4; mode++)
      for (log = 0; log <= 6; log++) {
        wk_fill(log);
        if (!(ntt_c[mode](wk_a, log) && wk_ntt_get(out, log))) bad_mode[mode]++;
      }
    for (mode = 0; mode < 4; mode++) {
      wk_fill(WK_BIG);
      if (!(ntt_c[mode](wk_a, WK_BIG) && wk_ntt_get(out, WK_BIG))) bad_mode[mode]++;
    }
    mix_state = mix_keep;
    for (i = 0, bad = 0; i < 3; i++)
      if (!(fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0)) bad++;
    ok_ntt_traps = bad == 0;
    for (i = 0, bad = 0; i < 4; i++)
      if (!wk_hash_get(out, leaf_want[i])) bad++;
    mleaf_ok = bad == 0;
    for (i = 0, bad = 0; i < 4; i++)
      if (!wk_hash_get(out, node_want[i])) bad++;
    mnode_ok = bad == 0;
    for (i = 0, bad = 0; i < 2; i++)
      if (!(fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0)) bad++;
    mleaf_trap = bad == 0;
    mnode_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    for (i = 0, bad = 0; i < 16; i++)
      if (!(fgets(trap, sizeof trap, out) != NULL && trap[0] == '0' + check_want[i] && strcmp(trap + 1, "\n") == 0 &&
            check_want[i] == (i < 10)))
        bad |= i < 10 ? 1u : 2u;
    mcheck_ok = check_built && (bad & 1u) == 0;
    mcheck_bad = check_built && (bad & 2u) == 0;
    mcheck_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    fsr_got = wk_fsroot_get(out, fsr_dig_want, fsr_seed_want);
    fsr_dig = fsr_built && (fsr_got & 1u) != 0;
    fsr_seed = fsr_built && (fsr_got & 2u) != 0;
    fsr_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    fsc_got = wk_fscols_get(out, &fsc);
    fsc_idx = fsc_built && (fsc_got & 1u) != 0;
    fsc_seed2 = fsc_built && (fsc_got & 2u) != 0;
    fsc_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    fch_ok = wk_fsch_get(out, fch_seed) == WK_FSCH && fch_ok;
    fch_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    prs_ref = wk_parse_get(out, prs_want, &prs_ok) == WK_PARSE - 1 && prs_vfy;
    prs_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    prs_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0 && prs_trap;
    vhd_got = wk_vhead_get(out, &fsc, prs_want, vhd_code, vpx_idx);
    vhd_nat = (vhd_got & 1u) != 0 && vhd_vfy;
    vhd_fmt = (vhd_got & 2u) != 0 && vhd_vfy;
    vhd_mrk = (vhd_got & 4u) != 0 && vhd_vfy;
    vhd_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    fpw_ok = wk_frpow_get(out, sample);
    fpw_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    vpx_got = wk_vprox_get(out, &fsc, vpx_idx, vpx_code);
    vpx_nat = (vpx_got & 1u) != 0 && vpx_vfy;
    vpx_bent = (vpx_got & 2u) != 0 && vpx_vfy && vpx_code == LIG_ERR_PROXIMITY;
    vpx_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    vqd_got = wk_vquad_get(out, vqd_code);
    vqd_nat = (vqd_got & 1u) != 0 && vqd_vfy;
    vqd_zero = (vqd_got & 2u) != 0 && vqd_vfy;
    vqd_quad = (vqd_got & 4u) != 0 && vqd_vfy;
    vqd_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    vls_got = wk_vlsum_get(out, vls_code);
    vls_nat = (vls_got & 1u) != 0 && vls_vfy;
    vls_k = (vls_got & 2u) != 0 && vls_vfy;
    vls_2k = (vls_got & 4u) != 0 && vls_vfy;
    vls_m1 = (vls_got & 8u) != 0 && vls_vfy;
    vls_k1 = (vls_got & 16u) != 0 && vls_vfy;
    vls_pair = (vls_got & 32u) != 0 && vls_vfy;
    vls_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    vfy_got = wk_verify_get(out, vfy_code);
    vfy_0 = (vfy_got & 1u) != 0 && vfy_built;
    vfy_7 = (vfy_got & 2u) != 0 && vfy_built;
    vfy_8 = (vfy_got & 4u) != 0 && vfy_built;
    vfy_9 = (vfy_got & 8u) != 0 && vfy_built;
    vfy_10 = (vfy_got & 16u) != 0 && vfy_built;
    vfy_11 = (vfy_got & 32u) != 0 && vfy_built;
    vfy_12 = (vfy_got & 64u) != 0 && vfy_built;
    vfy_13 = (vfy_got & 128u) != 0 && vfy_built;
    vfy_trap = fgets(trap, sizeof trap, out) != NULL && strcmp(trap, "trap\n") == 0;
    fix_got = wk_fix_get(out, fix_code);
    fix_0 = (fix_got & 1u) != 0 && fix_built;
    fix_8 = (fix_got & 2u) != 0 && fix_built;
    end = fgets(trap, sizeof trap, out) == NULL;
    row(fixed, "wasm frsub 0 - 1 = r - 1");
    row(pairs, "wasm frsub = zk_fr_sub on the 49 sample pairs (a - a = 0)");
    row(traps, "wasm frsub with 3 words traps");
    row(ok_inv, "wasm frinv = zk_fr_inv on the 7 samples");
    row(ok_inv0, "wasm frinv 0 = 0");
    row(ok_root, "wasm frroot = zk_fr_root for log 0 to 28");
    row(ok_root01, "wasm frroot 0 = 1 and frroot 1 = r - 1");
    row(ok_root29, "wasm frroot 29 traps");
    row(bad_mode[0] == 0, "wasm frntt 0 = zk_ntt for log 0 to 6 and log 15");
    row(bad_mode[1] == 0, "wasm frntt 1 = zk_intt for log 0 to 6 and log 15");
    row(bad_mode[2] == 0, "wasm frntt 2 = zk_coset_ntt for log 0 to 6 and log 15");
    row(bad_mode[3] == 0, "wasm frntt 3 = zk_coset_intt for log 0 to 6 and log 15");
    row(ok_ntt_traps, "wasm frntt with mode 4, a wrong count or log 29 traps");
    row(mleaf_ok, "wasm mleaf = zk_merkle_leaf on 0, 1, 3 and 17 samples");
    row(mnode_ok, "wasm mnode = zk_merkle_node on 4 pairs of leaf hashes (one with out = left)");
    row(mleaf_trap, "wasm mleaf with no count or too few words traps");
    row(mnode_trap, "wasm mnode with 8 words traps");
    row(mcheck_ok, "wasm mcheck = zk_merkle_check = 1 on 10 opens (log 1, 4 and 11; 1, 1, 2 and 309 leaves)");
    row(mcheck_bad, "wasm mcheck = zk_merkle_check = 0: sib byte, leaf byte, idx order, idx 2^11, hashes +- 1");
    row(mcheck_trap, "wasm mcheck with 8 words traps");
    row(fsr_dig, "wasm fsroot digest = lig_circuit_digest (smoke 0 0 5, SEED_A)");
    row(fsr_seed, "wasm fsroot seed = view root_seed (smoke 0 0 5, SEED_A)");
    row(fsr_trap, "wasm fsroot with 11 words traps");
    row(fsc_idx, "wasm fscols idx = lig_columns(kernel seed2) (smoke 0 0 5, SEED_A)");
    row(fsc_seed2, "wasm fscols seed2 opens the root: zk_merkle_check(lig_columns(seed2)) = 1");
    row(fsc_trap, "wasm fscols with 9 words traps");
    row(fch_ok, "wasm fsch = lig_challenge (48 lines: 3 seeds, dom 0 .. 3, at 0, 1, 308, 2^32 + 5)");
    row(fch_trap, "wasm fsch with 9 words traps");
    row(prs_ok, "wasm parse of the native proof gives 0 and the native layout");
    row(prs_ref, "wasm parse and lig_verify give 7 for 7 bad proofs");
    row(prs_trap, "wasm parse traps with 4 words for 9 bytes and with log_k 8");
    row(vhd_nat, "wasm vhead of the native proof gives 0, idx = lig_columns(seed2) and the q and column limbs");
    row(vhd_fmt, "wasm vhead and lig_verify give 7 for the 7 parse cases");
    row(vhd_mrk, "wasm vhead and lig_verify give 8 for a changed sib, root and column byte");
    row(vhd_trap, "wasm vhead with 10 words traps");
    row(fpw_ok, "wasm frpow = zk_fr_pow for e = 0, 1, 2, 2^31 + 5, 2^32 - 1 and 2654435769");
    row(fpw_trap, "wasm frpow with 4 words traps");
    row(vpx_nat, "wasm vprox of the native proof gives 0 and eta j = 5 w^idx_j, w = zk_fr_root(log_k + 2)");
    row(vpx_bent, "wasm vprox and lig_verify give 9 for the proof with q0 + 1");
    row(vpx_trap, "wasm vprox with 10 words traps");
    row(vqd_nat, "wasm vquad of the native proof gives 0");
    row(vqd_zero, "wasm vquad and lig_verify give 12 for the proof with q2 + 1");
    row(vqd_quad, "wasm vquad and lig_verify give 13 for the proof with q2 + x^k - 1");
    row(vqd_trap, "wasm vquad with 10 words traps");
    row(vls_nat, "wasm vlsum of the native proof gives 0");
    row(vls_k, "wasm vlsum and lig_verify give 10 for the proof with q1[0] + 1");
    row(vls_2k, "wasm vlsum and lig_verify give 10 for the proof with q1[k] + 1");
    row(vls_m1, "wasm vlsum and lig_verify give 10 for the proof with m1[0] + 1");
    row(vls_k1, "wasm vlsum and lig_verify give 11 for the proof with q1[1] + 1");
    row(vls_pair, "wasm vlsum and lig_verify give 11 for the proof with q1 + x^k - 1");
    row(vls_trap, "wasm vlsum with 10 words traps");
    row(vfy_0, "wasm verify of the native proof gives 0");
    row(vfy_7, "wasm verify and lig_verify give 7 for the bytes of vhead line 1");
    row(vfy_8, "wasm verify and lig_verify give 8 for the bytes of vhead line 8");
    row(vfy_9, "wasm verify and lig_verify give 9 for the proof with q0 + 1");
    row(vfy_10, "wasm verify and lig_verify give 10 for the proof with q1[0] + 1");
    row(vfy_11, "wasm verify and lig_verify give 11 for the proof with q1[1] + 1");
    row(vfy_12, "wasm verify and lig_verify give 12 for the proof with q2 + 1");
    row(vfy_13, "wasm verify and lig_verify give 13 for the proof with q2 + x^k - 1");
    row(vfy_trap, "wasm verify with 10 words traps");
    row(fix_0, "wasm verify and lig_verify give 0 for the gopenksk fixture proof");
    row(fix_8, "wasm verify and lig_verify give 8 for the gopenksk fixture proof with a column byte + 1");
    row(end, "wasm kernel: no out line after the last call");
    if (fixed && pairs && traps && ok_inv && ok_inv0 && ok_root && ok_root01 && ok_root29 &&
        bad_mode[0] + bad_mode[1] + bad_mode[2] + bad_mode[3] == 0 && ok_ntt_traps && mleaf_ok && mnode_ok &&
        mleaf_trap && mnode_trap && mcheck_ok && mcheck_bad && mcheck_trap && fsr_dig && fsr_seed && fsr_trap &&
        fsc_idx && fsc_seed2 && fsc_trap && fch_ok && fch_trap && prs_ok && prs_ref && prs_trap &&
        vhd_nat && vhd_fmt && vhd_mrk && vhd_trap && fpw_ok && fpw_trap && vpx_nat && vpx_bent &&
        vpx_trap && vqd_nat && vqd_zero && vqd_quad && vqd_trap &&
        vls_nat && vls_k && vls_2k && vls_m1 && vls_k1 && vls_pair && vls_trap &&
        vfy_0 && vfy_7 && vfy_8 && vfy_9 && vfy_10 && vfy_11 && vfy_12 && vfy_13 && vfy_trap && fix_0 && fix_8 &&
        end)
      puts("wasm kernel rows: passed (259 calls: frsub 51, frinv 8, frroot 30, frntt 35, mleaf 6, mnode 5, mcheck 17, "
           "fsroot 2, fscols 2, fsch 49, parse 10, vhead 12, frpow 7, vprox 3, vquad 4, vlsum 7, verify 11)");
  }
  node_tr_rows(&fsc);
  wk_cols_free(&fsc);
  if (out != NULL) fclose(out);
}

int main(int argc, char **argv) {
  if (argc == 4 && strcmp(argv[1], "prove") == 0) return prove_mode(argv[2], argv[3]);
  if (argc == 4 && strcmp(argv[1], "verify") == 0) return verify_mode(argv[2], argv[3]);
  if (argc != 1) {
    fprintf(stderr, "use: ligtool [prove NAME FILE | verify NAME FILE]\n");
    return 2;
  }
  fr_rows();
  ntt_rows();
  merkle_rows();
  lig_rows();
  wasm_kernel_rows();
  return failed ? 1 : 0;
}
