/* The node transcript makers of build/ligtool (S8 U4 and U5): the entry
 * signature, the digests, the entry and the short transcript of 5 entries
 * (S8-NOTES D334). Static functions only. Include it after wkframe.h (it
 * calls wk_parse_word) in a file that has ed25519.h, poseidon2.h and
 * sha512.h. */
#ifndef CHARTER_TEST_NODETR_H
#define CHARTER_TEST_NODETR_H

enum { NODE_ROW_LINK = 14, NODE_ROW_FROST = 15, NODE_ROW_BIND = 16 };
enum { NODE_ENTRY = 21, NODE_SIGNED = 13 };

static const uint8_t node_sk[32] = {0x7b, 0x1c, 0x33, 0xd3, 0xf5, 0x29, 0x1d, 0x85, 0xde, 0x66, 0x48,
                                    0x33, 0xbe, 0xb1, 0xad, 0x46, 0x9f, 0x7f, 0xb6, 0x02, 0x5a, 0x0e,
                                    0xc7, 0x8b, 0x3a, 0x79, 0x0c, 0x6e, 0x13, 0xa9, 0x83, 0x04};
static const uint8_t node_pk[32] = {0x15, 0xd2, 0x1c, 0xcd, 0x7e, 0xe4, 0x29, 0x59, 0x56, 0x2f, 0xc8,
                                    0xaa, 0x63, 0x22, 0x4c, 0x88, 0x51, 0xfb, 0x3e, 0xc8, 0x5a, 0x3f,
                                    0xaf, 0x66, 0x04, 0x0d, 0x38, 0x0f, 0xb9, 0x73, 0x86, 0x73};

/* The 8 * N bytes of the N words W, low byte first. */
static void node_bytes(uint8_t *out, const uint64_t *w, size_t n) {
  size_t i;
  for (i = 0; i < 8 * n; i++) out[i] = (uint8_t)(w[i / 8] >> (8 * (i % 8)));
}

/* SIG = the Schnorr signature of the N bytes MSG under the scalar SK with
   the public key PK (the form that FROST gives: no RFC 8032 clamp). 1 when
   ed25519_verify accepts it. */
static int node_sign(uint8_t sig[64], const uint8_t sk[32], const uint8_t pk[32], const uint8_t *msg, size_t n) {
  Sha512 h;
  uint8_t wide[64], r[32], k[32];
  sha512_init(&h);
  sha512_update(&h, sk, 32);
  sha512_update(&h, msg, n);
  sha512_final(&h, wide);
  ed25519_scalar_reduce(r, wide);
  ed25519_base_mul(sig, r);
  sha512_init(&h);
  sha512_update(&h, sig, 32);
  sha512_update(&h, pk, 32);
  sha512_update(&h, msg, n);
  sha512_final(&h, wide);
  ed25519_scalar_reduce(k, wide);
  ed25519_scalar_mul(k, k, sk);
  ed25519_scalar_add(sig + 32, r, k);
  return ed25519_verify(pk, msg, n, sig) == 1;
}

/* OUT = the 4 words of H(TAG, the N words W). */
static void node_digest(uint64_t tag, const uint64_t *w, size_t n, uint64_t out[4]) {
  Fr d;
  poseidon2_hash(tag, w, n, &d);
  fr_to_words(&d, out);
}

/* The entry INDEX at E: the index, PREV, the operation digest (the 4 words
   OPD), PID and the signature of the first 13 words. H gets the
   hash of the entry (tag 1, the chainStep record). 1 when the signature
   verifies. */
static int node_entry(uint64_t e[NODE_ENTRY], uint64_t index, const uint64_t prev[4], const uint64_t opd[4],
                      const uint64_t pid[4], uint64_t h[4]) {
  uint8_t msg[8 * NODE_SIGNED], sig[64];
  unsigned j;
  int ok;
  e[0] = index;
  for (j = 0; j < 4; j++) {
    e[1 + j] = prev[j];
    e[5 + j] = opd[j];
    e[9 + j] = pid[j];
  }
  node_bytes(msg, e, NODE_SIGNED);
  ok = node_sign(sig, node_sk, node_pk, msg, sizeof msg);
  for (j = 0; j < 8; j++) e[NODE_SIGNED + j] = wk_parse_word(sig + 8 * j);
  node_digest(1, e, NODE_ENTRY, h);
  return ok;
}

/* S8 U5 5a (S8-NOTES D334): the short transcript of 5 entries. The entry
   order is theta, amd, settle, credit, withdraw. r_0 = the head streams (cRel,
   cRef, cAdopt, cReject, q, p); r_i = the output streams of entry i. All
   streams are words. */
enum { NODE_ROW_OP = 17, NODE_ROW_EVAL = 19, NODE_OP_TAG = 17, NODE_STAGES = 5, NODE_HEAD = 6 };
enum { NODE_VK = 1, NODE_E1 = 5, NODE_HEAD_AT = 110, NODE_PUB_AT = 10, NODE_PLAN = 7 };
enum { NODE_THETA = 2, NODE_SETTLE = 3, NODE_CREDIT = 4, NODE_WITHDRAW = 5, NODE_AMD = 6 };

/* wZero (test/eval/words.txt 26): the link of entry 1. */
static const uint64_t node_h0[4] = {11769310338994659453ull, 18255806094016761155ull, 10047369145702573389ull,
                                    2706852425548109427ull};

/* A stage: the kind word (the FheKind value), the input and output counts and
   the plan (the clear inputs, then the clear outputs). */
typedef struct NodeStage {
  uint64_t kind;
  unsigned ni, no;
  uint64_t plan[NODE_PLAN];
} NodeStage;

static const NodeStage node_stage[NODE_STAGES] = {
    {NODE_THETA, 3, 1, {3, 2, 3, 0, 0, 0, 0}},
    {NODE_AMD, 4, 1, {4, 2, 4, 3, 0, 0, 0}},
    {NODE_SETTLE, 1, 3, {0, 1, 0, 1, 0, 0, 0}},
    {NODE_CREDIT, 5, 2, {0x00000000FFFFFFFFull, 0x123456789ABCDEF0ull, 1, 0, 1, 0x0000000100000000ull,
                         0x123456789ABCDEF0ull}},
    {NODE_WITHDRAW, 2, 2, {0x0000000100000000ull, 0x00000000FFFFFFFFull, 1, 1, 0, 0, 0}},
};

/* Output I of the stage KIND on the clear inputs V (the f of (1.2)). */
static uint64_t node_f(uint64_t kind, const uint64_t *v, unsigned i) {
  const uint64_t settle[3] = {v[0] == 0u, v[0] == 1u, v[0] <= 1u};
  return kind == NODE_THETA    ? (v[2] <= v[0] ? 0u : v[2] <= v[1] ? 1u : 2u)
         : kind == NODE_AMD    ? (v[2] <= v[0] ? 0u : v[3] < v[1] ? 1u : 2u)
         : kind == NODE_SETTLE ? settle[i % 3u]
         : kind == NODE_CREDIT ? v[i % 2u] + v[2u + i % 2u] * v[4]
         : i == 0              ? (uint64_t)(v[1] <= v[0])
                               : v[1] <= v[0] ? v[0] - v[1] : v[0];
}

/* The (1.2) compare of stage S on the clear words V (the inputs, then the
   outputs): each input is its plan; each output is f of the inputs and its
   plan. */
static int node_g1(unsigned s, const uint64_t *v) {
  const NodeStage *st = &node_stage[s % NODE_STAGES];
  unsigned i;
  int ok = 1;
  for (i = 0; i < st->ni; i++) ok &= v[i] == st->plan[i];
  for (i = 0; i < st->no; i++) {
    const uint64_t got = v[st->ni + i];
    ok &= got == node_f(st->kind, v, i) && got == st->plan[st->ni + i];
  }
  return ok;
}

/* Signs the first 13 words of E again (Q-S8-17). H gets the new hash of the
   entry. 1 when the signature verifies. */
static int node_resign(uint64_t e[NODE_ENTRY], uint64_t h[4]) {
  uint8_t msg[8 * NODE_SIGNED], sig[64];
  unsigned j;
  int ok;
  node_bytes(msg, e, NODE_SIGNED);
  ok = node_sign(sig, node_sk, node_pk, msg, sizeof msg);
  for (j = 0; j < 8; j++) e[NODE_SIGNED + j] = wk_parse_word(sig + 8 * j);
  node_digest(1, e, NODE_ENTRY, h);
  return ok;
}

/* OUT = opD = H(17, [KIND, PUB, M, the PUB words PUBW, the M words R, then M0
   and the M0 words R0 when M0 > 0]) (D334 (e1)). 0 on a memory fault. */
static int node_opd(uint64_t out[4], uint64_t kind, size_t pub, const uint64_t *pubw, size_t m, const uint64_t *r,
                    size_t m0, const uint64_t *r0) {
  const size_t n = 3 + pub + m + (m0 > 0 ? 1 + m0 : 0);
  uint64_t *w = malloc(n * sizeof *w);
  if (w == NULL) return 0;
  w[0] = kind;
  w[1] = pub;
  w[2] = m;
  memcpy(w + 3, pubw, pub * sizeof *w);
  memcpy(w + 3 + pub, r, m * sizeof *w);
  if (m0 > 0) {
    w[3 + pub + m] = m0;
    memcpy(w + 4 + pub + m, r0, m0 * sizeof *w);
  }
  node_digest(NODE_OP_TAG, w, n, out);
  free(w);
  return 1;
}

/* The count of the proof words of the frame F of LEN words (word 0 = the byte
   count of the proof). 0 when the frame is too short or the proof is empty. */
static size_t node_proof_words(const uint64_t *f, size_t len) {
  const uint64_t pw = len > 0 ? f[0] / 8u + (f[0] % 8u != 0u) : 0u;
  return pw < len ? (size_t)pw : 0;
}

/* T of D334 (e4): [5, vk (4), e_1 to e_5 (21 words each), m_0, r_0, then for
   each entry len_i, frame_i, kind_i, m_i, r_i]. Entry i takes FRAME[(i - 1) %
   2] (LEN words: word 0 = the byte count of the proof, the PUB public words
   start at word 10, the proof words are the last words). *COUNT = the word
   count. H[i - 1] = the hash of entry i. NULL when the memory, a frame or a
   signature fails; the caller frees the result. */
static uint64_t *node_transcript5(const size_t len[2], const uint64_t *const frame[2], size_t pub, size_t m0,
                                  const uint64_t *r0, const size_t m[NODE_STAGES],
                                  const uint64_t *const r[NODE_STAGES], size_t *count, uint64_t h[NODE_STAGES][4]) {
  size_t n = NODE_HEAD_AT + 1 + m0, at = NODE_HEAD_AT + 1 + m0;
  uint64_t pid[4], opd[4] = {0, 0, 0, 0};
  const uint64_t *prev = node_h0;
  uint64_t *t;
  unsigned i;
  int ok = 1;
  for (i = 0; i < NODE_STAGES; i++) n += 3 + len[i % 2] + m[i];
  t = malloc(n * sizeof *t);
  if (t == NULL) return NULL;
  t[0] = NODE_STAGES;
  for (i = 0; i < 4; i++) t[NODE_VK + i] = wk_parse_word(node_pk + 8 * i);
  t[NODE_HEAD_AT] = m0;
  memcpy(t + NODE_HEAD_AT + 1, r0, m0 * sizeof *t);
  for (i = 0; i < NODE_STAGES; i++) {
    const size_t l = len[i % 2];
    const uint64_t *fw = frame[i % 2];
    const size_t pw = node_proof_words(fw, l);
    t[at] = l;
    memcpy(t + at + 1, fw, l * sizeof *t);
    t[at + 1 + l] = node_stage[i].kind;
    t[at + 2 + l] = m[i];
    memcpy(t + at + 3 + l, r[i], m[i] * sizeof *t);
    node_digest(15, fw + l - pw, pw, pid);
    ok = ok && pw > 0 && l >= NODE_PUB_AT + pub &&
         node_opd(opd, node_stage[i].kind, pub, fw + NODE_PUB_AT, m[i], r[i], i == 0 ? m0 : 0, r0);
    ok = ok && node_entry(t + NODE_E1 + NODE_ENTRY * i, i + 1u, prev, opd, pid, h[i]);
    prev = h[i];
    at += 3 + l + m[i];
  }
  *count = n;
  if (!ok) free(t);
  return ok ? t : NULL;
}

/* One entry of node_accept: entry I + 1 of T with the link PREV and the key
   PK. Its segment starts at T[AT]. *NEXT = the start of the next segment.
   The result = 0 or the code. */
static unsigned node_accept_entry(const uint64_t *t, size_t count, size_t pub, unsigned i, const uint64_t prev[4],
                                  const uint8_t pk[32], size_t at, size_t *next) {
  const uint64_t *e = t + NODE_E1 + NODE_ENTRY * i, *fw;
  const size_t m0 = i == 0 ? (size_t)t[NODE_HEAD_AT] : 0;
  uint8_t msg[8 * NODE_SIGNED], sig[64];
  uint64_t d[4];
  size_t len, m, pw;
  if (e[0] != i + 1u || memcmp(e + 1, prev, 4 * sizeof *e) != 0) return NODE_ROW_LINK;
  node_bytes(msg, e, NODE_SIGNED);
  node_bytes(sig, e + NODE_SIGNED, 8);
  if (ed25519_verify(pk, msg, sizeof msg, sig) != 1) return NODE_ROW_FROST;
  if (at >= count || t[at] > count - at - 1) return NODE_ROW_OP;
  len = (size_t)t[at];
  fw = t + at + 1;
  pw = node_proof_words(fw, len);
  if (pw == 0) return NODE_ROW_BIND;
  node_digest(15, fw + len - pw, pw, d);
  if (memcmp(e + 9, d, sizeof d) != 0) return NODE_ROW_BIND;
  if (len < NODE_PUB_AT + pub || count - at - 1 - len < 2 || t[at + 2 + len] > count - at - 3 - len) return NODE_ROW_OP;
  m = (size_t)t[at + 2 + len];
  if (!node_opd(d, t[at + 1 + len], pub, fw + NODE_PUB_AT, m, t + at + 3 + len, m0, t + NODE_HEAD_AT + 1))
    return NODE_ROW_OP;
  if (memcmp(e + 5, d, sizeof d) != 0) return NODE_ROW_OP;
  *next = at + 3 + len + m;
  return 0;
}

/* The native model of the 5b check of T (COUNT words; PUB public words in
   each frame): for each entry the index and the link from wZero (14), the
   signature (15), piD (16) and opD (17). The result = the first code, with
   *INDEX = its entry (1-based), or 0 with *INDEX = 0. The model fails closed:
   a segment that does not fit in COUNT, words after the last segment or a
   memory fault give 17. */
static unsigned node_accept(const uint64_t *t, size_t count, size_t pub, unsigned *index) {
  uint8_t pk[32];
  uint64_t prev[4];
  size_t at, next = 0;
  unsigned i, code = 0;
  *index = 1;
  if (count <= NODE_HEAD_AT || t[0] != NODE_STAGES || t[NODE_HEAD_AT] > count - NODE_HEAD_AT - 1) return NODE_ROW_OP;
  at = NODE_HEAD_AT + 1 + (size_t)t[NODE_HEAD_AT];
  node_bytes(pk, t + NODE_VK, 4);
  memcpy(prev, node_h0, sizeof prev);
  for (i = 0; i < NODE_STAGES && code == 0; i++) {
    *index = i + 1u;
    code = node_accept_entry(t, count, pub, i, prev, pk, at, &next);
    node_digest(1, t + NODE_E1 + NODE_ENTRY * i, NODE_ENTRY, prev);
    at = next;
  }
  if (code == 0 && at != count) code = NODE_ROW_OP;
  if (code == 0) *index = 0;
  return code;
}

#endif
