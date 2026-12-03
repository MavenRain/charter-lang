/* The frame writer of the Wasm verify lines (S8 U3, D274, D295): the vhead
   core of the wasm kernel rows of test/ligtool.c and of the node mode of
   build/ligzk (test/zktool.c with ZK_LIG, make check-node). Static functions
   only; each tool includes this file one time. */
#ifndef CHARTER_WKFRAME_H
#define CHARTER_WKFRAME_H

#include <stddef.h>
#include <stdint.h>
#include <stdio.h>

#include "front/lig.h"
#include "front/zk.h"

/* The word of the 8 bytes at B, low byte first. */
static uint64_t wk_parse_word(const uint8_t *b) {
  uint64_t w = 0;
  unsigned k;
  for (k = 8; k > 0; k--) w = w << 8 | (uint64_t)b[k - 1];
  return w;
}

/* Word I of the INPUTS inputs, then the outputs: 4 words for each element
   (2 limbs in each word, the low limb first). */
static uint64_t wk_vhead_fr(const ZkFr *input, uint32_t inputs, const ZkFr *output, size_t i) {
  const ZkFr *e = i < (size_t)inputs * 4u ? &input[i / 4] : &output[i / 4 - inputs];
  return (uint64_t)e->limb[2 * (i % 4)] | (uint64_t)e->limb[2 * (i % 4) + 1] << 32;
}

/* The frame of the N bytes BUF for the circuit Z with the params S and the
   public values INPUT and OUTPUT (D281): n, log_k, rows, l, n, vrows, trows,
   inputs, outputs, nwords (5 + the code words), the inputs and the outputs
   (4 words each), the circuit words inputs weights outputs vals instrs and
   the code words, then the bytes (8 in each word, low byte first; BUF has 0
   bytes up to a multiple of 8). wk_vhead_count is the word count. */
static size_t wk_vhead_count(const ZkCircuit *z, size_t n) {
  return 15u + (size_t)(z->inputs + z->outputs) * 4u + z->code.count + (n + 7) / 8;
}

/* Word I of that frame (I is below wk_vhead_count). */
static uint64_t wk_vhead_word(const ZkCircuit *z, const LigParams *s, const ZkFr *input, const ZkFr *output,
                              const uint8_t *buf, size_t n, size_t i) {
  const uint32_t head[14] = {(uint32_t)s->log_k, (uint32_t)s->rows,  (uint32_t)s->l,  (uint32_t)s->n,
                             (uint32_t)s->vrows, (uint32_t)s->trows, z->inputs,       z->outputs,
                             (uint32_t)(5 + z->code.count), z->inputs, z->weights,    z->outputs,
                             z->vals,            z->instrs};
  const size_t pub = (size_t)(z->inputs + z->outputs) * 4u;
  if (i == 0) return (uint64_t)n;
  if (i < 10) return head[i - 1];
  if (i < 10 + pub) return wk_vhead_fr(input, z->inputs, output, i - 10);
  if (i < 15 + pub) return head[i - 1 - pub];
  if (i < 15 + pub + z->code.count) return (uint32_t)z->code.word[i - 15 - pub];
  return wk_parse_word(buf + 8 * (i - 15 - pub - z->code.count));
}

/* The line NAME (vhead, vprox or verify): the name, then the frame words. */
static void wk_vhead_core(FILE *in, const char *name, const ZkCircuit *z, const LigParams *s, const ZkFr *input,
                          const ZkFr *output, const uint8_t *buf, size_t n) {
  const size_t count = wk_vhead_count(z, n);
  size_t i;
  fprintf(in, "\n%s", name);
  for (i = 0; i < count; i++)
    fprintf(in, " %llu", (unsigned long long)wk_vhead_word(z, s, input, output, buf, n, i));
}

#endif
