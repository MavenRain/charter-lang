#include "front/mpczk.h"

#include <stdlib.h>
#include <string.h>

static void put_le(uint8_t *out, uint64_t v, unsigned n) {
  unsigned i;
  for (i = 0; i < n; i++)
    out[i] = (uint8_t)((v >> (8u * i)) & 0xffu);
}

static uint64_t get_le(const uint8_t *in, unsigned n) {
  uint64_t v = 0;
  unsigned i;
  for (i = 0; i < n; i++)
    v |= (uint64_t)in[i] << (8u * i);
  return v;
}

static int fr_u64_exact(const ZkFr *x, uint64_t *out) {
  unsigned i;
  if (!zk_canonical(x))
    return 0;
  for (i = 2; i < ZK_LIMBS; i++)
    if (x->limb[i] != 0)
      return 0;
  *out = (uint64_t)x->limb[0] | ((uint64_t)x->limb[1] << 32);
  return 1;
}

static void sha512_put_le(Sha512 *s, uint64_t v, unsigned n) {
  uint8_t buf[8];
  put_le(buf, v, n);
  sha512_update(s, buf, n);
}

static void sha512_put_fr(Sha512 *s, const ZkFr *x) {
  uint8_t buf[ZK_LIMBS * 4];
  unsigned i;
  for (i = 0; i < ZK_LIMBS; i++)
    put_le(buf + 4u * i, x->limb[i], 4);
  sha512_update(s, buf, sizeof buf);
}

static void exclude_bad_prover(MpcFaultSet *fs, unsigned party) {
  uint8_t bit;
  if (party < 1 || party > TSHARE_PARTIES)
    return;
  bit = (uint8_t)(1u << (party - 1));
  if (!(fs->mask & bit)) {
    fs->mask |= bit;
    fs->reason[party - 1] = MPC_ZK_FAULT_BAD_PROOF;
  }
}

MpcErr mpczk_build_circuit(ZkCircuit *c, const MpcZkSpec *spec) {
  uint32_t mw, nin, nout;
  if (c == NULL || spec == NULL)
    return MPC_ERR_SIZE;
  memset(c, 0, sizeof *c);
  switch (spec->tag) {
  case MPC_ZK_GTOSS_0:
    mw = zk_gtoss_weights(0);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 17, mw, 0);
    zk_gtoss(c, 0);
    break;
  case MPC_ZK_GTOSS_1:
    mw = zk_gtoss_weights(1);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 49, mw, 1);
    zk_gtoss(c, 1);
    break;
  case MPC_ZK_GDEAL_NOISE: {
    const uint32_t cls = ZK_GDEAL_NOISE;
    if ((spec->top != 2 && spec->top != 4) || spec->count < 1 || spec->count > ZK_GDEAL_MAX ||
        spec->bound_bits < 1 || spec->bound_bits > 62)
      return MPC_ERR_SLOT;
    mw = zk_gdeal_weights(cls, spec->top, spec->count, spec->bound_bits);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 3, mw, ZK_GDEAL_PARTIES);
    zk_gdeal(c, cls, spec->top, spec->count, spec->bound_bits);
    break;
  }
  case MPC_ZK_GDEAL_R: {
    const uint32_t cls = ZK_GDEAL_R;
    if ((spec->top != 2 && spec->top != 4) || spec->count < 1 || spec->count > ZK_GDEAL_MAX)
      return MPC_ERR_SLOT;
    mw = zk_gdeal_weights(cls, spec->top, spec->count, 0);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 3, mw, ZK_GDEAL_PARTIES);
    zk_gdeal(c, cls, spec->top, spec->count, 0);
    break;
  }
  case MPC_ZK_GDEAL_ZERO: {
    const uint32_t cls = ZK_GDEAL_ZERO;
    if (spec->top != 4 || spec->count < 1 || spec->count > ZK_GDEAL_MAX)
      return MPC_ERR_SLOT;
    mw = zk_gdeal_weights(cls, 4, spec->count, 0);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 3, mw, ZK_GDEAL_PARTIES);
    zk_gdeal(c, cls, 4, spec->count, 0);
    break;
  }
  case MPC_ZK_GBIT:
    mw = zk_gbit_weights();
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 10, mw, 11);
    zk_gbit(c);
    break;
  case MPC_ZK_GOPEN:
    if (spec->open_fam > ZK_GOPEN_SQ2 || spec->open_keys > 1)
      return MPC_ERR_SLOT;
    if (spec->open_fam > ZK_GOPEN_CAST && spec->open_keys != 0)
      return MPC_ERR_SLOT;
    mw = zk_gopen_weights(spec->open_fam, spec->open_level, spec->open_keys);
    if (mw == 0)
      return MPC_ERR_SLOT;
    nin = spec->open_fam <= ZK_GOPEN_CAST ? 6u + ZK_GOPEN_N : 6u + ZK_GOPEN_GN;
    nout = TSHARE_PARTIES + (spec->open_fam <= ZK_GOPEN_CAST ? spec->open_keys * (ZK_GOPEN_N + 1u) : 0u);
    zk_init(c, nin, mw, nout);
    zk_gopen(c, spec->open_fam, spec->open_level, spec->open_keys);
    break;
  case MPC_ZK_GWORD:
    if (spec->word_count != 1 && spec->word_count != 2)
      return MPC_ERR_SLOT;
    mw = zk_gword_weights(spec->word_count);
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 3u * ZK_GDEAL_PARTIES, mw, spec->word_count);
    zk_gword(c, spec->word_count);
    break;
  case MPC_ZK_GFLOOD:
    mw = zk_gflood_weights();
    if (mw == 0)
      return MPC_ERR_SLOT;
    zk_init(c, 1, mw, ZK_GDEAL_PARTIES);
    zk_gflood(c);
    break;
  default:
    return MPC_ERR_SLOT;
  }
  if (c->err != ZK_OK) {
    zk_free(c);
    memset(c, 0, sizeof *c);
    return MPC_ERR_SIZE;
  }
  return MPC_OK;
}

static MpcErr check_expected_inputs(const MpcZkSpec *spec, unsigned sender, const ZkFr *input, uint32_t inputs,
                                    const ZkFr *output, uint32_t outputs) {
  uint32_t i;
  uint64_t v, fam;
  if ((inputs > 0 && input == NULL) || (outputs > 0 && output == NULL))
    return MPC_ERR_SIZE;
  for (i = 0; i < inputs; i++)
    if (!zk_canonical(&input[i]))
      return MPC_ERR_SIZE;
  for (i = 0; i < outputs; i++)
    if (!zk_canonical(&output[i]))
      return MPC_ERR_SIZE;
  switch (spec->tag) {
  case MPC_ZK_GTOSS_0:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 17)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[0], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GTOSS_1:
    if (spec->subject != 0 || inputs != 49)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GDEAL_NOISE:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 3)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[1], &v))
      return MPC_ERR_SLOT;
    fam = v >> 40;
    if (fam < 1 || fam > 5)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[2], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GDEAL_R:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 3)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[1], &v) || (v >> 40) != 7u)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[2], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GDEAL_ZERO:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 3 || spec->top != 4)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[1], &v) || (v >> 40) != 8u)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[2], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GBIT:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 10)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[2], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GOPEN:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs < 6)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[2], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GWORD:
    if (spec->subject != 0 || inputs != 3u * ZK_GDEAL_PARTIES)
      return MPC_ERR_SLOT;
    return MPC_OK;
  case MPC_ZK_GFLOOD:
    if (spec->subject < 1 || spec->subject > TSHARE_PARTIES || inputs != 1)
      return MPC_ERR_SLOT;
    if (!fr_u64_exact(&input[0], &v) || v != sender || v != spec->subject)
      return MPC_ERR_SLOT;
    return MPC_OK;
  default:
    return MPC_ERR_SLOT;
  }
}

MpcErr mpczk_binding(uint8_t out[SHA512_BYTES], const MpcRoster *r, uint32_t msg_round, unsigned sender,
                     const MpcZkSpec *spec, const ZkFr *input, uint32_t inputs, const ZkFr *output, uint32_t outputs) {
  static const uint8_t dom[4] = {'C', 'H', 'Z', 'B'};
  Sha512 st;
  uint32_t i;
  if (out == NULL || r == NULL || spec == NULL)
    return MPC_ERR_SIZE;
  if (sender < 1 || sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if ((inputs > 0 && input == NULL) || (outputs > 0 && output == NULL))
    return MPC_ERR_SIZE;
  for (i = 0; i < inputs; i++)
    if (!zk_canonical(&input[i]))
      return MPC_ERR_SIZE;
  for (i = 0; i < outputs; i++)
    if (!zk_canonical(&output[i]))
      return MPC_ERR_SIZE;
  sha512_init(&st);
  sha512_update(&st, dom, 4);
  sha512_update(&st, r->session_id, MPC_SESSION_BYTES);
  sha512_put_le(&st, r->epoch, 8);
  sha512_put_le(&st, msg_round, 4);
  sha512_put_le(&st, sender, 1);
  sha512_put_le(&st, (uint16_t)spec->tag, 2);
  sha512_put_le(&st, spec->statement_round, 4);
  sha512_put_le(&st, spec->subject, 1);
  sha512_put_le(&st, inputs, 4);
  for (i = 0; i < inputs; i++)
    sha512_put_fr(&st, &input[i]);
  sha512_put_le(&st, outputs, 4);
  for (i = 0; i < outputs; i++)
    sha512_put_fr(&st, &output[i]);
  sha512_final(&st, out);
  return MPC_OK;
}

MpcErr mpczk_pack_body(uint8_t **out_body, uint32_t *out_len, const MpcRoster *r, uint32_t msg_round, unsigned sender,
                       const MpcZkSpec *spec, const ZkFr *input, uint32_t inputs, const ZkFr *output, uint32_t outputs,
                       const LigProof *proof) {
  uint8_t binding[SHA512_BYTES];
  uint8_t *buf;
  uint32_t total;
  MpcErr e;
  if (out_body == NULL || out_len == NULL || proof == NULL || proof->byte == NULL || proof->count == 0)
    return MPC_ERR_SIZE;
  *out_body = NULL;
  *out_len = 0;
  if (proof->count > (size_t)(MPC_BODY_MAX - MPC_ZK_BODY_HDR_BYTES))
    return MPC_ERR_SIZE;
  e = mpczk_binding(binding, r, msg_round, sender, spec, input, inputs, output, outputs);
  if (e != MPC_OK)
    return e;
  total = (uint32_t)(MPC_ZK_BODY_HDR_BYTES + proof->count);
  buf = malloc(total);
  if (buf == NULL)
    return MPC_ERR_SIZE;
  put_le(buf + MPC_ZK_OFF_TAG, (uint16_t)spec->tag, 2);
  put_le(buf + MPC_ZK_OFF_ROUND, spec->statement_round, 4);
  buf[MPC_ZK_OFF_SUBJECT] = spec->subject;
  memcpy(buf + MPC_ZK_OFF_BINDING, binding, SHA512_BYTES);
  put_le(buf + MPC_ZK_OFF_PROOF_LEN, (uint32_t)proof->count, 4);
  memcpy(buf + MPC_ZK_BODY_HDR_BYTES, proof->byte, proof->count);
  *out_body = buf;
  *out_len = total;
  return MPC_OK;
}

MpcErr mpczk_prove_send(MpcPartyNet *net, MpcMsg *out_msg, uint8_t **out_body, uint32_t msg_round,
                        const MpcZkSpec *spec, const ZkWitness *wit, const uint8_t lig_seed[LIG_SEED_BYTES]) {
  ZkCircuit c;
  LigProof pr = {NULL, 0};
  uint8_t *body = NULL;
  uint32_t body_len = 0;
  MpcErr e;
  LigErr le;
  if (net == NULL || out_msg == NULL || out_body == NULL || spec == NULL || wit == NULL || lig_seed == NULL)
    return MPC_ERR_SIZE;
  *out_body = NULL;
  e = mpczk_build_circuit(&c, spec);
  if (e != MPC_OK)
    return e;
  le = lig_prove(&c, wit, lig_seed, &pr);
  if (le != LIG_OK) {
    lig_proof_free(&pr);
    zk_free(&c);
    return MPC_ERR_PROOF;
  }
  e = mpczk_pack_body(&body, &body_len, &net->roster, msg_round, net->id, spec, wit->input, wit->inputs, wit->output,
                      wit->outputs, &pr);
  lig_proof_free(&pr);
  zk_free(&c);
  if (e != MPC_OK)
    return e;
  e = mpctrans_send(net, out_msg, msg_round, MPC_KIND_ZK_PROOF, 0, body, body_len);
  if (e != MPC_OK) {
    free(body);
    return e;
  }
  *out_body = body;
  return MPC_OK;
}

MpcErr mpczk_verify(MpcFaultSet *fs, const MpcRoster *r, const MpcMsg *msg, const MpcZkSpec *spec,
                    const ZkFr *expected_input, uint32_t inputs, const ZkFr *expected_output, uint32_t outputs) {
  ZkCircuit c;
  uint8_t expected_binding[SHA512_BYTES];
  uint16_t wire_tag;
  uint32_t wire_round, proof_len;
  uint8_t wire_subject;
  MpcErr e;
  LigErr le;
  if (fs == NULL || r == NULL || msg == NULL || spec == NULL)
    return MPC_ERR_SIZE;
  e = mpctrans_verify(r, msg);
  if (e != MPC_OK)
    return e;
  if (msg->hdr.kind != MPC_KIND_ZK_PROOF)
    return MPC_ERR_SLOT;
  if (msg->hdr.receiver != 0)
    return MPC_ERR_RECEIVER;
  e = mpcfault_quorum(fs, r->t);
  if (e != MPC_OK)
    return e;
  if (mpcfault_is_excluded(fs, msg->hdr.sender))
    return MPC_ERR_EXCLUDED;
  if (spec->subject != 0 && msg->hdr.sender != spec->subject)
    return MPC_ERR_SLOT;
  e = mpczk_build_circuit(&c, spec);
  if (e != MPC_OK)
    return e;
  if (inputs != c.inputs || outputs != c.outputs ||
      check_expected_inputs(spec, msg->hdr.sender, expected_input, inputs, expected_output, outputs) != MPC_OK) {
    zk_free(&c);
    return MPC_ERR_SLOT;
  }
  if (msg->hdr.body_len < MPC_ZK_BODY_HDR_BYTES)
    goto bad_proof;
  wire_tag = (uint16_t)get_le(msg->body + MPC_ZK_OFF_TAG, 2);
  wire_round = (uint32_t)get_le(msg->body + MPC_ZK_OFF_ROUND, 4);
  wire_subject = msg->body[MPC_ZK_OFF_SUBJECT];
  proof_len = (uint32_t)get_le(msg->body + MPC_ZK_OFF_PROOF_LEN, 4);
  if (wire_tag != (uint16_t)spec->tag || wire_round != spec->statement_round || wire_subject != spec->subject ||
      proof_len == 0 || (uint64_t)MPC_ZK_BODY_HDR_BYTES + proof_len != msg->hdr.body_len)
    goto bad_proof;
  e = mpczk_binding(expected_binding, r, msg->hdr.round, msg->hdr.sender, spec, expected_input, inputs,
                    expected_output, outputs);
  if (e != MPC_OK) {
    zk_free(&c);
    return e;
  }
  if (memcmp(msg->body + MPC_ZK_OFF_BINDING, expected_binding, SHA512_BYTES) != 0)
    goto bad_proof;
  le = lig_verify(&c, expected_input, inputs, expected_output, outputs, msg->body + MPC_ZK_BODY_HDR_BYTES, proof_len);
  if (le == LIG_ERR_MEMORY) {
    zk_free(&c);
    return MPC_ERR_FULL;
  }
  if (le != LIG_OK)
    goto bad_proof;
  zk_free(&c);
  return MPC_OK;

bad_proof:
  zk_free(&c);
  exclude_bad_prover(fs, msg->hdr.sender);
  if (mpcfault_quorum(fs, r->t) != MPC_OK)
    return MPC_ERR_QUORUM;
  return MPC_ERR_PROOF;
}

MpcErr mpczk_note_missing(MpcFaultSet *fs, const MpcRoster *r, unsigned sender) {
  if (fs == NULL || r == NULL)
    return MPC_ERR_SIZE;
  if (sender < 1 || sender > TSHARE_PARTIES)
    return MPC_ERR_BAD_PARTY;
  if (mpcfault_quorum(fs, r->t) != MPC_OK)
    return MPC_ERR_QUORUM;
  if (mpcfault_is_excluded(fs, sender))
    return MPC_ERR_EXCLUDED;
  exclude_bad_prover(fs, sender);
  if (mpcfault_quorum(fs, r->t) != MPC_OK)
    return MPC_ERR_QUORUM;
  return MPC_ERR_PROOF;
}
