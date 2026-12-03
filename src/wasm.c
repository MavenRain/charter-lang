/* The Wasm back end. It writes a Wasm 1.0 (MVP) binary module directly.

   Module layout:
   - Function 0 is the internal allocator `alloc (bytes : i32) -> i64`. It
     bumps the mutable i64 global 0 (the heap pointer) over memory 0. When a
     block does not fit, it grows the memory. When the memory cannot grow (the
     maximum is WASM_MAX_PAGES), it traps.
   - Function 1 + K is IR entry K, exported as its name. Each parameter and the
     result is an i64. Each entry first resets the heap pointer to 0, and it
     traps on a Bool argument larger than 1.
   - A stream entry (IrFunc.stream, Q-S3-7) has one parameter: the count n of
     the input words at address 0. Its heap starts at 8n, and its result is
     the address of the block [m, the m output words]. A module with a stream
     entry also exports memory 0 as `memory`.
   - A word is 8 bytes. Word K of the block at address A is at A + 8K.

   Each entry has three i64 scratch locals after the IR locals: S and S + 1
   hold the operands of SUB, ADD_CARRY and MUL_CARRY, and S + 2 holds the
   address of an ALLOC. An operator reads its operands into S and S + 1 only
   after both operand expressions are done, so a nested operator cannot
   overwrite them.

   Each sized part (a section, a function body) is written in two passes: the
   first pass counts the bytes, the second pass writes them after the size.
   So the back end needs no buffer. */
#include <stdint.h>
#include <string.h>

#include "front/ed25519.h"
#include "front/fhe.h"
#include "front/poseidon2.h"
#include "front/sha512.h"
#include "front/tfhe.h"
#include "target.h"
#include "wasm_kernel.h"

#define WASM_MAX_PAGES 16384u /* 1 GiB, the arena limit of langc eval */
#define WASM_DEPTH_MAX 2000u

enum {
  OP_UNREACHABLE = 0x00,
  OP_BLOCK = 0x02,
  OP_LOOP = 0x03,
  OP_IF = 0x04,
  OP_ELSE = 0x05,
  OP_END = 0x0B,
  OP_BR = 0x0C,
  OP_BR_IF = 0x0D,
  OP_BR_TABLE = 0x0E,
  OP_RETURN = 0x0F,
  OP_CALL = 0x10,
  OP_SELECT = 0x1B,
  OP_LOCAL_GET = 0x20,
  OP_LOCAL_SET = 0x21,
  OP_LOCAL_TEE = 0x22,
  OP_GLOBAL_GET = 0x23,
  OP_GLOBAL_SET = 0x24,
  OP_I64_LOAD = 0x29,
  OP_I64_LOAD8_U = 0x31,
  OP_I64_LOAD32_U = 0x35,
  OP_I64_STORE = 0x37,
  OP_I64_STORE8 = 0x3C,
  OP_I64_STORE32 = 0x3E,
  OP_MEMORY_SIZE = 0x3F,
  OP_MEMORY_GROW = 0x40,
  OP_I32_CONST = 0x41,
  OP_I64_CONST = 0x42,
  OP_I32_EQ = 0x46,
  OP_I64_EQZ = 0x50,
  OP_I64_EQ = 0x51,
  OP_I64_NE = 0x52,
  OP_I64_LT_U = 0x54,
  OP_I64_GT_U = 0x56,
  OP_I64_LE_U = 0x58,
  OP_I64_GE_U = 0x5A,
  OP_I64_ADD = 0x7C,
  OP_I64_SUB = 0x7D,
  OP_I64_MUL = 0x7E,
  OP_I64_DIV_U = 0x80,
  OP_I64_AND = 0x83,
  OP_I64_OR = 0x84,
  OP_I64_XOR = 0x85,
  OP_I64_SHL = 0x86,
  OP_I64_SHR_S = 0x87,
  OP_I64_SHR_U = 0x88,
  OP_I64_ROTR = 0x8A,
  OP_I32_WRAP_I64 = 0xA7,
  OP_I64_EXTEND_I32_U = 0xAD,
  TYPE_I32 = 0x7F,
  TYPE_I64 = 0x7E,
  TYPE_FUNC = 0x60,
  TYPE_EMPTY = 0x40,
  ALIGN_WORD = 3
};

enum {
  SECTION_TYPE = 1,
  SECTION_FUNCTION = 3,
  SECTION_MEMORY = 5,
  SECTION_GLOBAL = 6,
  SECTION_EXPORT = 7,
  SECTION_CODE = 10,
  SECTION_DATA = 11
};

/* The f64 and i32 ops of the TFHE kernels (S5 U2a). */
enum {
  OP_F64_LOAD = 0x2B,
  OP_F64_STORE = 0x39,
  OP_F64_CONST = 0x44,
  OP_I32_LT_U = 0x49,
  OP_I32_GE_U = 0x4F,
  OP_F64_LT = 0x63,
  OP_F64_GE = 0x66,
  OP_I32_ADD = 0x6A,
  OP_I32_SUB = 0x6B,
  OP_I32_MUL = 0x6C,
  OP_I32_REM_U = 0x70,
  OP_I32_OR = 0x72,
  OP_I32_EQZ = 0x45,
  OP_I32_AND = 0x71,
  OP_I32_SHL = 0x74,
  OP_I32_SHR_U = 0x76,
  OP_I64_DIV_S = 0x7F,
  OP_F64_NEG = 0x9A,
  OP_F64_FLOOR = 0x9C,
  OP_F64_NEAREST = 0x9E,
  OP_F64_ADD = 0xA0,
  OP_F64_SUB = 0xA1,
  OP_F64_MUL = 0xA2,
  OP_I64_TRUNC_F64_S = 0xB0,
  OP_F64_CONVERT_I64_S = 0xB9,
  TYPE_F64 = 0x7C
};

/* A byte sink. With out == NULL it only counts. */
/* S8 U5 k3a (S8-NOTES D365): fbase and tbase = the function index base and
   the type index base of the TFHE parts (tfhe_call, part_tfhe_functions).
   Each writer sets them to 0; sized() copies them into its count sink. */
typedef struct {
  FILE *out;
  size_t count;
  FILE *err;
  uint32_t fbase;
  uint32_t tbase;
} Sink;

typedef int (*Part)(Sink *s, const void *arg);

const char target_name[] = "wasm";

static int put_byte(Sink *s, unsigned v) {
  s->count++;
  return s->out == NULL || fputc((int)(v & 0xFFu), s->out) != EOF;
}

static int put_uleb(Sink *s, uint64_t v) {
  int ok = 1;
  for (; ok && v >= 0x80u; v >>= 7) ok = put_byte(s, (unsigned)(v & 0x7Fu) | 0x80u);
  return ok && put_byte(s, (unsigned)v);
}

/* Signed LEB128 of the two's complement value of V. */
static int put_sleb(Sink *s, uint64_t v) {
  uint64_t fill = (v >> 63) != 0 ? ~(~(uint64_t)0 >> 7) : 0;
  unsigned low = (unsigned)(v & 0x7Fu);
  uint64_t rest = (v >> 7) | fill;
  int last = (rest == 0 && (low & 0x40u) == 0) || (rest == ~(uint64_t)0 && (low & 0x40u) != 0);
  int ok = put_byte(s, last ? low : low | 0x80u);
  return ok && (last || put_sleb(s, rest));
}

static int put_name(Sink *s, const char *name) {
  size_t i;
  size_t len = strlen(name);
  int ok = put_uleb(s, len);
  for (i = 0; i < len && ok; i++) ok = put_byte(s, (unsigned char)name[i]);
  return ok;
}

/* Writes the byte size of PART, then PART. */
static int sized(Sink *s, Part part, const void *arg) {
  Sink count = {NULL, 0, s->err, s->fbase, s->tbase};
  return part(&count, arg) && put_uleb(s, count.count) && part(s, arg);
}

static int section(Sink *s, unsigned id, Part part, const void *arg) {
  return put_byte(s, id) && sized(s, part, arg);
}

static int op2(Sink *s, unsigned op, uint64_t imm) {
  return put_byte(s, op) && put_uleb(s, imm);
}

static int i64_const(Sink *s, uint64_t v) {
  return put_byte(s, OP_I64_CONST) && put_sleb(s, v);
}

static int i32_const(Sink *s, uint64_t v) {
  return put_byte(s, OP_I32_CONST) && put_sleb(s, v);
}

static int memarg(Sink *s, unsigned op, uint32_t word) {
  return put_byte(s, op) && put_uleb(s, ALIGN_WORD) && put_uleb(s, 8u * (uint64_t)word);
}

static int deep(Sink *s) {
  fprintf(s->err, "langc: WASM_DEPTH: -: the IR nests deeper than %u levels\n", WASM_DEPTH_MAX);
  return 0;
}

static int emit_expr(Sink *s, const IrExpr *e, uint32_t t, unsigned depth);

/* The operands are on the stack. Moves them to the scratch locals T, T + 1. */
static int operands(Sink *s, uint32_t t) {
  return op2(s, OP_LOCAL_SET, t + 1u) && op2(s, OP_LOCAL_SET, t);
}

static int emit_op(Sink *s, IrOp op, uint32_t t) {
  switch (op) {
    case IR_OP_ADD:
      return put_byte(s, OP_I64_ADD);
    case IR_OP_SUB: /* select(a - b, 0, a >= b) */
      return operands(s, t) && op2(s, OP_LOCAL_GET, t) && op2(s, OP_LOCAL_GET, t + 1u) && put_byte(s, OP_I64_SUB) &&
             i64_const(s, 0) && op2(s, OP_LOCAL_GET, t) && op2(s, OP_LOCAL_GET, t + 1u) && put_byte(s, OP_I64_GE_U) &&
             put_byte(s, OP_SELECT);
    case IR_OP_MUL:
      return put_byte(s, OP_I64_MUL);
    case IR_OP_EQ:
      return put_byte(s, OP_I64_EQ) && put_byte(s, OP_I64_EXTEND_I32_U);
    case IR_OP_LE:
      return put_byte(s, OP_I64_LE_U) && put_byte(s, OP_I64_EXTEND_I32_U);
    case IR_OP_ADD_CARRY: /* a + b < a, modulo 2^64 */
      return operands(s, t) && op2(s, OP_LOCAL_GET, t) && op2(s, OP_LOCAL_GET, t + 1u) && put_byte(s, OP_I64_ADD) &&
             op2(s, OP_LOCAL_GET, t) && put_byte(s, OP_I64_LT_U) && put_byte(s, OP_I64_EXTEND_I32_U);
    case IR_OP_MUL_CARRY:
      /* Exact: a * b > 2^64 - 1 if and only if b > floor((2^64 - 1) / a), for
         a > 0. For a = 0 the divisor is 1, and no b is larger than 2^64 - 1. */
      return operands(s, t) && op2(s, OP_LOCAL_GET, t + 1u) && i64_const(s, ~(uint64_t)0) && i64_const(s, 1) &&
             op2(s, OP_LOCAL_GET, t) && op2(s, OP_LOCAL_GET, t) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_SELECT) &&
             put_byte(s, OP_I64_DIV_U) && put_byte(s, OP_I64_GT_U) && put_byte(s, OP_I64_EXTEND_I32_U);
    case IR_OP_OR:
      return put_byte(s, OP_I64_OR);
  }
  return 0;
}

static int emit_expr(Sink *s, const IrExpr *e, uint32_t t, unsigned depth) {
  if (depth > WASM_DEPTH_MAX) return deep(s);
  switch (e->kind) {
    case IR_EXPR_CONST:
      return i64_const(s, e->value);
    case IR_EXPR_LOCAL:
      return op2(s, OP_LOCAL_GET, e->local);
    case IR_EXPR_BINARY:
      return emit_expr(s, e->left, t, depth + 1u) && emit_expr(s, e->right, t, depth + 1u) && emit_op(s, e->op, t);
    case IR_EXPR_LOAD:
      return emit_expr(s, e->left, t, depth + 1u) && put_byte(s, OP_I32_WRAP_I64) && memarg(s, OP_I64_LOAD, e->field);
  }
  return 0;
}

/* KERNEL is K, the index of the first kernel function. */
static int emit_block(Sink *s, const IrBlock *b, uint32_t t, uint32_t kernel, unsigned depth);
static int emit_kernel(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth);
static int emit_frost(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth);

/* local := alloc(8 * n); word k := fields[k]. The address waits in T + 2. */
static int emit_alloc(Sink *s, const IrStmt *st, uint32_t t, unsigned depth) {
  size_t k;
  int ok = i32_const(s, 8u * (uint64_t)st->field_count) && op2(s, OP_CALL, 0) && op2(s, OP_LOCAL_SET, t + 2u);
  for (k = 0; k < st->field_count && ok; k++) {
    ok = op2(s, OP_LOCAL_GET, t + 2u) && put_byte(s, OP_I32_WRAP_I64) && emit_expr(s, st->fields[k], t, depth + 1u) &&
         memarg(s, OP_I64_STORE, (uint32_t)k);
  }
  return ok && op2(s, OP_LOCAL_GET, t + 2u) && op2(s, OP_LOCAL_SET, st->local);
}

/* Blocks: exit, trap, then arm n - 1 down to arm 0 (the innermost). br_table
   label k ends the block of arm k, so the code of arm k follows. A value of
   n or more takes label n, the trap block. After arm k, label n - k is the
   exit block. */
static int emit_switch(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth) {
  size_t k;
  size_t n = st->arm_count;
  int ok = put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY);
  for (k = 0; k < n && ok; k++) ok = put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY);
  ok = ok && emit_expr(s, st->expr, t, depth + 1u) && op2(s, OP_LOCAL_TEE, t) && put_byte(s, OP_I32_WRAP_I64) &&
       i32_const(s, n) && op2(s, OP_LOCAL_GET, t) && i64_const(s, n) && put_byte(s, OP_I64_LT_U) &&
       put_byte(s, OP_SELECT) && op2(s, OP_BR_TABLE, n);
  for (k = 0; k <= n && ok; k++) ok = put_uleb(s, k);
  for (k = 0; k < n && ok; k++) {
    ok = put_byte(s, OP_END) && emit_block(s, &st->arms[k], t, kernel, depth + 1u) && op2(s, OP_BR, n - k);
  }
  return ok && put_byte(s, OP_END) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END);
}

/* counter := expr; then, at the top of each run, leave when counter = 0 or
   (for WHILE) local = 0. counter decreases by 1 after each run. */
static int emit_loop(Sink *s, const IrStmt *st, int is_while, uint32_t t, uint32_t kernel, unsigned depth) {
  return emit_expr(s, st->expr, t, depth + 1u) && op2(s, OP_LOCAL_SET, st->counter) && put_byte(s, OP_BLOCK) &&
         put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, st->counter) && put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 1) &&
         (!is_while || (op2(s, OP_LOCAL_GET, st->local) && put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 1))) &&
         emit_block(s, &st->body, t, kernel, depth + 1u) && op2(s, OP_LOCAL_GET, st->counter) && i64_const(s, 1) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, st->counter) && op2(s, OP_BR, 0) && put_byte(s, OP_END) &&
         put_byte(s, OP_END);
}

static int emit_stmt(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth) {
  if (depth > WASM_DEPTH_MAX) return deep(s);
  switch (st->kind) {
    case IR_STMT_SET:
      return emit_expr(s, st->expr, t, depth + 1u) && op2(s, OP_LOCAL_SET, st->local);
    case IR_STMT_ALLOC:
      return emit_alloc(s, st, t, depth);
    case IR_STMT_IF: /* expr = 0: otherwise, else: body */
      return emit_expr(s, st->expr, t, depth + 1u) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) &&
             put_byte(s, TYPE_EMPTY) && emit_block(s, &st->otherwise, t, kernel, depth + 1u) && put_byte(s, OP_ELSE) &&
             emit_block(s, &st->body, t, kernel, depth + 1u) && put_byte(s, OP_END);
    case IR_STMT_SWITCH:
      return emit_switch(s, st, t, kernel, depth);
    case IR_STMT_REPEAT:
      return emit_loop(s, st, 0, t, kernel, depth);
    case IR_STMT_WHILE:
      return emit_loop(s, st, 1, t, kernel, depth);
    case IR_STMT_TRAP:
      return put_byte(s, OP_UNREACHABLE);
    case IR_STMT_RETURN:
      return emit_expr(s, st->expr, t, depth + 1u) && put_byte(s, OP_RETURN);
    case IR_STMT_KERNEL:
      return st->counter == IR_KERNEL_FROST ? emit_frost(s, st, t, kernel, depth) : emit_kernel(s, st, t, kernel, depth);
  }
  return 0;
}

static int emit_block(Sink *s, const IrBlock *b, uint32_t t, uint32_t kernel, unsigned depth) {
  size_t i;
  int ok = depth <= WASM_DEPTH_MAX || deep(s);
  for (i = 0; i < b->count && ok; i++) ok = emit_stmt(s, b->items[i], t, kernel, depth + 1u);
  return ok;
}

/* alloc (bytes : i32) -> i64, local 1 = the new end:
   old := heap; end := old + bytes; if end > memory bytes { grow by
   ceil(end / 65536) - pages; trap on -1 }; heap := end; return old. */
static int part_alloc(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 1) && put_uleb(s, 1) && put_byte(s, TYPE_I64) && op2(s, OP_GLOBAL_GET, 0) &&
         op2(s, OP_GLOBAL_GET, 0) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_EXTEND_I32_U) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 1) && op2(s, OP_MEMORY_SIZE, 0) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && i64_const(s, 16) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_GT_U) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 65535) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 16) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_MEMORY_SIZE, 0) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I32_WRAP_I64) &&
         op2(s, OP_MEMORY_GROW, 0) && i32_const(s, ~(uint64_t)0) && put_byte(s, OP_I32_EQ) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END) && put_byte(s, OP_END) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_GLOBAL_SET, 0) && put_byte(s, OP_END);
}

/* Traps when the Bool parameter K is larger than 1. */
static int bool_guard(Sink *s, const IrFunc *fn, size_t k) {
  return fn->params[k] == IR_SCALAR_NAT ||
         (op2(s, OP_LOCAL_GET, k) && i64_const(s, 1) && put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) &&
          put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END));
}

/* Validate n before scaling it: the input must fit in the current memory.
   This also prevents a count at least 2^61 from wrapping the heap start. */
static int stream_guard(Sink *s, const IrFunc *fn) {
  return !fn->stream ||
    (op2(s, OP_LOCAL_GET, 0) && op2(s, OP_MEMORY_SIZE, 0) && put_byte(s, OP_I64_EXTEND_I32_U) &&
     i64_const(s, 13) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_GT_U) &&
     put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END));
}

/* The heap start: 0, or 8n after the n input words of a stream entry. */
static int heap_start(Sink *s, const IrFunc *fn) {
  return fn->stream ? op2(s, OP_LOCAL_GET, 0) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) : i64_const(s, 0);
}

/* The arg of part_entry: the function and K, the index of the first kernel
   function. */
typedef struct {
  const IrFunc *fn;
  uint32_t kernel;
} Entry;

static int part_entry(Sink *s, const void *arg) {
  const Entry *entry = arg;
  const IrFunc *fn = entry->fn;
  uint32_t t = fn->local_count;
  size_t k;
  int ok = put_uleb(s, 1) && put_uleb(s, (uint64_t)(fn->local_count - fn->param_count) + 3u) &&
           put_byte(s, TYPE_I64) && stream_guard(s, fn) && heap_start(s, fn) && op2(s, OP_GLOBAL_SET, 0);
  for (k = 0; k < fn->param_count && ok; k++) ok = bool_guard(s, fn, k);
  return ok && emit_block(s, &fn->body, t, entry->kernel, 0) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END);
}

/* The Ed25519 kernel functions, in order (the comment "The Ed25519 verify
   kernel" below has the shapes). */
enum {
  ED_CARRY,
  ED_MUL,
  ED_ADD,
  ED_SUB,
  ED_POW2523,
  ED_PACK,
  ED_EQUAL,
  ED_PADD,
  ED_PMUL,
  ED_DECODE,
  ED_MODL,
  ED_VERIFY,
  ED_FUNCS
};

/* The kernel functions: the comment "The Poseidon2 kernel" below has the
   list, then the SHA-512 kernel and the ED_FUNCS Ed25519 functions (S4 U5).
   KERNEL_TYPES: reduce, mul and add, permute, hash, merkle, then carry, equal
   and decode, verify. */
enum {
  KERNEL_REDUCE,
  KERNEL_MUL,
  KERNEL_ADD,
  KERNEL_PERMUTE,
  KERNEL_HASH,
  KERNEL_MERKLE,
  KERNEL_SHA512,
  KERNEL_ED,
  KERNEL_FUNCS = KERNEL_ED + ED_FUNCS
};
enum { KERNEL_TYPES = 8 };

static int kernel_types(Sink *s);
static int kernel_functions(Sink *s, uint32_t base);
static int kernel_code(Sink *s, const uint32_t *kernel);
static int block_kernel(const IrBlock *b, unsigned depth);

/* 1 when ST is or holds an IR_STMT_KERNEL. */
static int stmt_kernel(const IrStmt *st, unsigned depth) {
  size_t k;
  int found = 0;
  switch (st->kind) {
    case IR_STMT_KERNEL:
      return 1;
    case IR_STMT_IF:
      return block_kernel(&st->body, depth + 1u) || block_kernel(&st->otherwise, depth + 1u);
    case IR_STMT_SWITCH:
      for (k = 0; k < st->arm_count && !found; k++) found = block_kernel(&st->arms[k], depth + 1u);
      return found;
    case IR_STMT_REPEAT:
    case IR_STMT_WHILE:
      return block_kernel(&st->body, depth + 1u);
    case IR_STMT_SET:
    case IR_STMT_ALLOC:
    case IR_STMT_TRAP:
    case IR_STMT_RETURN:
      return 0;
  }
  return 0;
}

/* Past WASM_DEPTH_MAX the scan stops: emit_stmt refuses that IR. */
static int block_kernel(const IrBlock *b, unsigned depth) {
  size_t i;
  int found = 0;
  for (i = 0; i < b->count && !found && depth <= WASM_DEPTH_MAX; i++) found = stmt_kernel(b->items[i], depth + 1u);
  return found;
}

/* 1 when a function of PROG has an IR_STMT_KERNEL: the module then has the
   kernel after its entries (Q-S4-10 (a)). */
static int prog_kernel(const IrProgram *prog) {
  size_t i;
  int found = 0;
  for (i = 0; i < prog->func_count && !found; i++) found = block_kernel(&prog->funcs[i].body, 0);
  return found;
}

static int part_types(Sink *s, const void *arg) {
  const IrProgram *prog = arg;
  int kernel = prog_kernel(prog);
  size_t i;
  size_t k;
  int ok = put_uleb(s, 1u + prog->func_count + (kernel ? (unsigned)KERNEL_TYPES : 0u)) && put_byte(s, TYPE_FUNC) && put_uleb(s, 1) && put_byte(s, TYPE_I32) &&
           put_uleb(s, 1) && put_byte(s, TYPE_I64);
  for (i = 0; i < prog->func_count && ok; i++) {
    ok = put_byte(s, TYPE_FUNC) && put_uleb(s, prog->funcs[i].param_count);
    for (k = 0; k < prog->funcs[i].param_count && ok; k++) ok = put_byte(s, TYPE_I64);
    ok = ok && put_uleb(s, 1) && put_byte(s, TYPE_I64);
  }
  return ok && (!kernel || kernel_types(s));
}

static int part_functions(Sink *s, const void *arg) {
  const IrProgram *prog = arg;
  size_t i;
  int kernel = prog_kernel(prog);
  int ok = put_uleb(s, 1u + prog->func_count + (kernel ? (unsigned)KERNEL_FUNCS : 0u));
  for (i = 0; i <= prog->func_count && ok; i++) ok = put_uleb(s, i);
  return ok && (!kernel || kernel_functions(s, 1u + (uint32_t)prog->func_count));
}

static int part_memory(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 1) && put_byte(s, 1) && put_uleb(s, 1) && put_uleb(s, WASM_MAX_PAGES);
}

static int part_global(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 1) && put_byte(s, TYPE_I64) && put_byte(s, 1) && i64_const(s, 0) && put_byte(s, OP_END);
}

static int part_exports(Sink *s, const void *arg) {
  const IrProgram *prog = arg;
  size_t i;
  int stream = 0;
  int ok;
  for (i = 0; i < prog->func_count; i++) stream = stream || prog->funcs[i].stream;
  ok = put_uleb(s, prog->func_count + (size_t)stream);
  for (i = 0; i < prog->func_count && ok; i++) {
    ok = put_name(s, prog->funcs[i].name) && put_byte(s, 0) && put_uleb(s, 1u + i);
  }
  return ok && (!stream || (put_name(s, "memory") && put_byte(s, 2) && put_uleb(s, 0)));
}

static int part_code(Sink *s, const void *arg) {
  const IrProgram *prog = arg;
  size_t i;
  uint32_t kernel = 1u + (uint32_t)prog->func_count;
  int has_kernel = prog_kernel(prog);
  int ok = put_uleb(s, 1u + prog->func_count + (has_kernel ? (unsigned)KERNEL_FUNCS : 0u)) && sized(s, part_alloc, NULL);
  for (i = 0; i < prog->func_count && ok; i++) {
    Entry entry = {&prog->funcs[i], kernel};
    ok = sized(s, part_entry, &entry);
  }
  return ok && (!has_kernel || kernel_code(s, &kernel));
}

/* The Poseidon2 kernel (S4 U2, Q-C6, the leaf-lang Q9 (a) mechanism):
   internal functions over BN254 Fr that mirror src/front/poseidon2.c. An
   element is 8 limbs of 32 bits, low limb first: limb K of the element at
   address A is the word at A + 8K (64 bytes). The arithmetic is in
   Montgomery form, R = 2^256. The constants (r, R^2, n' and the round
   constants in Montgomery form) come from the C, one source, as i64.const
   immediates: a data segment at a fixed address would collide with the
   stream input and the heap. The kernel does not call alloc: each caller
   gives a scratch address.

   With K the index of the first kernel function:
   - K + 0 reduce (out, x0 .. x7, hi): out := x - r when hi != 0 or x >= r,
     else x (the final conditional subtract).
   - K + 1 mul (out, a, b): out := a b R^-1 mod r, the CIOS of mont_mul. OUT
     can be A or B.
   - K + 2 add (out, a, b): out := a + b mod r.
   - K + 3 permute (state, scratch): poseidon2_permute on the 3 canonical
     elements at STATE. SCRATCH is 192 bytes.
   - K + 4 hash (tag, words, n, out, scratch): poseidon2_hash; OUT gets the
     digest element. SCRATCH is 448 bytes.
   - K + 5 merkle (words, n, out, scratch): merkleRoot over the FreeMon
     Digest chain at WORDS; OUT gets the root element. SCRATCH is 1056
     bytes.

   An IR module has the kernel only when a function has an IR_STMT_KERNEL
   (Q-S4-10 (a)): K = 1 + func_count, after the entries, so each other
   module stays as it was. The kernel test module (wasm_write_kernel_test)
   has K + 0 .. K + 4 at K = 0, then its entries and the SHA-512 kernel
   (part_sha512; an IR module gets it with the frostVerify lowering). */

/* The locals after the parameters. */
enum { REDUCE_HI = 9, REDUCE_D = 10, REDUCE_BORROW = 18, REDUCE_KEEP = 19 };
enum { MUL_A = 3, MUL_B = 11, MUL_T = 19, MUL_CARRY = 29, MUL_M = 30 };
enum { ADD_S = 3, ADD_CARRY = 11 };
enum { HASH_TAG, HASH_WORDS, HASH_N, HASH_OUT, HASH_SCRATCH, HASH_BLOCKS, HASH_K, HASH_W };

/* Byte offsets in the scratch of permute (the sum, the S-box temporary, the
   constant) and of hash (the state, the scratch of permute, the word), and
   the size of the hash scratch. */
enum { PERM_SUM = 0, PERM_TMP = 64, PERM_CONST = 128, HASH_PERM = 192, HASH_WORD = 384, HASH_BYTES = 448 };

/* The Wasm 1.0 module header. */
static const unsigned char header[8] = {0x00, 0x61, 0x73, 0x6D, 0x01, 0x00, 0x00, 0x00};

/* An element address: the base address in a local plus a byte offset. */
typedef struct {
  uint32_t local;
  uint32_t bytes;
} Slot;

/* Element I of the state at the base address in local L. */
static Slot element(uint32_t l, unsigned i) {
  Slot at = {l, 64u * i};
  return at;
}

/* Pushes the i64 address of AT. */
static int slot_addr(Sink *s, Slot at) {
  return op2(s, OP_LOCAL_GET, at.local) && (at.bytes == 0 || (i64_const(s, at.bytes) && put_byte(s, OP_I64_ADD)));
}

/* Pushes the base address in local L as an i32, before a load or a store. */
static int base_of(Sink *s, uint32_t l) {
  return op2(s, OP_LOCAL_GET, l) && put_byte(s, OP_I32_WRAP_I64);
}

/* Pushes word K of the block at local L. */
static int load_at(Sink *s, uint32_t l, uint32_t k) {
  return base_of(s, l) && memarg(s, OP_I64_LOAD, k);
}

static int mask32(Sink *s) {
  return i64_const(s, 0xFFFFFFFFu) && put_byte(s, OP_I64_AND);
}

/* Pops V: local LOW := V mod 2^32, local HIGH := V >> 32. */
static int split(Sink *s, uint32_t low, uint32_t high) {
  return op2(s, OP_LOCAL_TEE, low) && i64_const(s, 32) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, high) &&
         op2(s, OP_LOCAL_GET, low) && mask32(s) && op2(s, OP_LOCAL_SET, low);
}

/* Words K and K + 1 of the block at local L := the low and the high 32 bits
   of local V. */
static int store_split(Sink *s, uint32_t l, uint32_t k, uint32_t v) {
  return base_of(s, l) && op2(s, OP_LOCAL_GET, v) && mask32(s) && memarg(s, OP_I64_STORE, k) && base_of(s, l) &&
         op2(s, OP_LOCAL_GET, v) && i64_const(s, 32) && put_byte(s, OP_I64_SHR_U) && memarg(s, OP_I64_STORE, k + 1u);
}

/* Pushes word K | word K + 1 << 32 of the block at local L. */
static int join(Sink *s, uint32_t l, uint32_t k) {
  return load_at(s, l, k) && load_at(s, l, k + 1u) && i64_const(s, 32) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_OR);
}

/* Stores the limbs of V at AT. */
static int store_element(Sink *s, Slot at, Fr v) {
  unsigned k;
  int ok = 1;
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, at.local) && i64_const(s, v.limb[k]) && memarg(s, OP_I64_STORE, at.bytes / 8u + k);
  return ok;
}

/* Calls the kernel function F (out, a, b). */
static int call3(Sink *s, uint32_t f, Slot out, Slot a, Slot b) {
  return slot_addr(s, out) && slot_addr(s, a) && slot_addr(s, b) && op2(s, OP_CALL, f);
}

/* Declares N i64 locals after the parameters. */
static int i64_locals(Sink *s, unsigned n) {
  return put_uleb(s, 1) && put_uleb(s, n) && put_byte(s, TYPE_I64);
}

/* local 1 := 8n, the heap start of a stream entry. */
static int heap_local(Sink *s) {
  return op2(s, OP_LOCAL_GET, 0) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, 1);
}

/* reduce: d := x - r with the borrow in bit 63 of each limb difference (the
   subtract of poseidon2.c); keep x when (hi | (borrow ^ 1)) = 0. */
static int part_reduce(Sink *s, const void *arg) {
  Fr r = fr_modulus();
  unsigned k;
  int ok = i64_locals(s, REDUCE_KEEP + 1u - REDUCE_D);
  (void)arg;
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = op2(s, OP_LOCAL_GET, 1u + k) && i64_const(s, r.limb[k]) && put_byte(s, OP_I64_SUB) &&
         op2(s, OP_LOCAL_GET, REDUCE_BORROW) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, REDUCE_D + k) &&
         i64_const(s, 63) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, REDUCE_BORROW) &&
         op2(s, OP_LOCAL_GET, REDUCE_D + k) && mask32(s) && op2(s, OP_LOCAL_SET, REDUCE_D + k);
  ok = ok && op2(s, OP_LOCAL_GET, REDUCE_HI) && op2(s, OP_LOCAL_GET, REDUCE_BORROW) && i64_const(s, 1) &&
       put_byte(s, OP_I64_XOR) && put_byte(s, OP_I64_OR) && put_byte(s, OP_I64_EQZ) &&
       put_byte(s, OP_I64_EXTEND_I32_U) && op2(s, OP_LOCAL_SET, REDUCE_KEEP);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, 0) && op2(s, OP_LOCAL_GET, 1u + k) && op2(s, OP_LOCAL_GET, REDUCE_D + k) &&
         op2(s, OP_LOCAL_GET, REDUCE_KEEP) && put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_SELECT) &&
         memarg(s, OP_I64_STORE, k);
  return ok && put_byte(s, OP_END);
}

/* mul: the CIOS loop of mont_mul, unrolled. a and b go to locals first, so
   OUT can be A or B. Each step x + y z + c is at most 2^64 - 1. */
static int part_mul(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Fr r = fr_modulus();
  unsigned i;
  unsigned j;
  int ok = i64_locals(s, MUL_M + 1u - MUL_A);
  for (j = 0; j < FR_LIMBS && ok; j++)
    ok = load_at(s, 1, j) && op2(s, OP_LOCAL_SET, MUL_A + j) && load_at(s, 2, j) && op2(s, OP_LOCAL_SET, MUL_B + j);
  for (i = 0; i < FR_LIMBS && ok; i++) {
    ok = i64_const(s, 0) && op2(s, OP_LOCAL_SET, MUL_CARRY);
    /* t[j] + a[j] b[i] + carry */
    for (j = 0; j < FR_LIMBS && ok; j++)
      ok = op2(s, OP_LOCAL_GET, MUL_T + j) && op2(s, OP_LOCAL_GET, MUL_A + j) && op2(s, OP_LOCAL_GET, MUL_B + i) &&
           put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, MUL_CARRY) &&
           put_byte(s, OP_I64_ADD) && split(s, MUL_T + j, MUL_CARRY);
    /* t[N] + carry; m := t[0] n' mod 2^32; carry := (t[0] + m r[0]) >> 32 */
    ok = ok && op2(s, OP_LOCAL_GET, MUL_T + 8u) && op2(s, OP_LOCAL_GET, MUL_CARRY) && put_byte(s, OP_I64_ADD) &&
         split(s, MUL_T + 8u, MUL_T + 9u) && op2(s, OP_LOCAL_GET, MUL_T) && i64_const(s, fr_n_prime()) &&
         put_byte(s, OP_I64_MUL) && mask32(s) && op2(s, OP_LOCAL_SET, MUL_M) && op2(s, OP_LOCAL_GET, MUL_T) &&
         op2(s, OP_LOCAL_GET, MUL_M) && i64_const(s, r.limb[0]) && put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) &&
         i64_const(s, 32) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, MUL_CARRY);
    /* t[j - 1] := t[j] + m r[j] + carry */
    for (j = 1; j < FR_LIMBS && ok; j++)
      ok = op2(s, OP_LOCAL_GET, MUL_T + j) && op2(s, OP_LOCAL_GET, MUL_M) && i64_const(s, r.limb[j]) &&
           put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, MUL_CARRY) &&
           put_byte(s, OP_I64_ADD) && split(s, MUL_T + j - 1u, MUL_CARRY);
    /* t[N - 1] := t[N] + carry mod 2^32; t[N] := t[N + 1] + the high part */
    ok = ok && op2(s, OP_LOCAL_GET, MUL_T + 8u) && op2(s, OP_LOCAL_GET, MUL_CARRY) && put_byte(s, OP_I64_ADD) &&
         split(s, MUL_T + 7u, MUL_CARRY) && op2(s, OP_LOCAL_GET, MUL_T + 9u) && op2(s, OP_LOCAL_GET, MUL_CARRY) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, MUL_T + 8u);
  }
  ok = ok && op2(s, OP_LOCAL_GET, 0);
  for (j = 0; j <= FR_LIMBS && ok; j++) ok = op2(s, OP_LOCAL_GET, MUL_T + j);
  return ok && op2(s, OP_CALL, *kernel + KERNEL_REDUCE) && put_byte(s, OP_END);
}

/* add: the limb sum with the carry, then reduce with the carry out as hi. */
static int part_add(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  unsigned k;
  int ok = i64_locals(s, ADD_CARRY + 1u - ADD_S);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = load_at(s, 1, k) && load_at(s, 2, k) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, ADD_CARRY) &&
         put_byte(s, OP_I64_ADD) && split(s, ADD_S + k, ADD_CARRY);
  ok = ok && op2(s, OP_LOCAL_GET, 0);
  for (k = 0; k <= FR_LIMBS && ok; k++) ok = op2(s, OP_LOCAL_GET, ADD_S + k);
  return ok && op2(s, OP_CALL, *kernel + KERNEL_REDUCE) && put_byte(s, OP_END);
}

/* The locals of sub after the parameters. */
enum { SUB_T = 3, SUB_BORROW = 11, SUB_S = 12, SUB_CARRY = 20 };

/* sub (out, a, b): out := a - b mod r for canonical A and B (S8 U1, D167; a
   function of the Ligero kernel, not of the Poseidon2 kernel). t := r - b
   with the borrow in bit 63 of each limb difference (the chain of reduce),
   s := a + t with the carry, then reduce with the carry out as hi. t is in
   1 .. r and s is below 2r: the result is canonical. OUT can be A or B. */
static int part_fr_sub(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Fr r = fr_modulus();
  unsigned k;
  int ok = i64_locals(s, SUB_CARRY + 1u - SUB_T);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = i64_const(s, r.limb[k]) && load_at(s, 2, k) && put_byte(s, OP_I64_SUB) &&
         op2(s, OP_LOCAL_GET, SUB_BORROW) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, SUB_T + k) &&
         i64_const(s, 63) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, SUB_BORROW) &&
         op2(s, OP_LOCAL_GET, SUB_T + k) && mask32(s) && op2(s, OP_LOCAL_SET, SUB_T + k);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = load_at(s, 1, k) && op2(s, OP_LOCAL_GET, SUB_T + k) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, SUB_CARRY) && put_byte(s, OP_I64_ADD) && split(s, SUB_S + k, SUB_CARRY);
  ok = ok && op2(s, OP_LOCAL_GET, 0);
  for (k = 0; k <= FR_LIMBS && ok; k++) ok = op2(s, OP_LOCAL_GET, SUB_S + k);
  return ok && op2(s, OP_CALL, *kernel + KERNEL_REDUCE) && put_byte(s, OP_END);
}

/* The Ligero field kernels after sub (S8 U1, D167): the 2-part of r - 1, the
   generator of the units, and the first scratch element of the work block
   of roots. */
enum { FR_TWO_ADICITY = 28, FR_GENERATOR = 5, ROOTS_SCRATCH = FR_TWO_ADICITY + 1 };

/* The element V for a V below 2^32. */
static Fr fr_small(uint64_t v) {
  Fr x = {{0}};
  x.limb[0] = v;
  return x;
}

/* r - D for a small D (limb arithmetic with a borrow). */
static Fr fr_r_minus(uint64_t d) {
  Fr e = fr_modulus();
  unsigned k;
  for (k = 0; k < FR_LIMBS; k++) {
    uint64_t borrow = e.limb[k] < d;
    e.limb[k] = (e.limb[k] - d) & 0xFFFFFFFFu;
    d = borrow;
  }
  return e;
}

/* E >> 28 (limb k + 1 is read before it is shifted). */
static Fr fr_shr_adicity(Fr e) {
  unsigned k;
  for (k = 0; k < FR_LIMBS; k++) {
    uint64_t high = k + 1u < FR_LIMBS ? e.limb[k + 1u] << (32 - FR_TWO_ADICITY) : 0u;
    e.limb[k] = (e.limb[k] >> FR_TWO_ADICITY | high) & 0xFFFFFFFFu;
  }
  return e;
}

static int exp_bit(Fr e, unsigned i) {
  return (int)(e.limb[i / 32u] >> (i % 32u) & 1u);
}

/* out := base^E by square and multiply from the top bit of E, one call of
   mul for each step (S8 U1, D167). Montgomery in and out. The chain runs in
   ACC and the last step writes OUT: OUT can be BASE or ACC; ACC is not
   BASE. E is 2 or more (the emitter fails for a smaller E). */
static int pow_chain(Sink *s, uint32_t mul, Slot out, Slot acc, Slot base, Fr e) {
  unsigned top, i;
  int ok;
  for (top = 32u * FR_LIMBS; top > 0 && !exp_bit(e, top - 1u); top--) {
  }
  ok = top >= 2;
  for (i = top - 1u; i > 0 && ok; i--) {
    int bit = exp_bit(e, i - 1u);
    Slot from = i == top - 1u ? base : acc;
    ok = call3(s, mul, i == 1 && !bit ? out : acc, from, from) &&
         (!bit || call3(s, mul, i == 1 ? out : acc, acc, base));
  }
  return ok;
}

/* inv (out, a, tmp): out := a^(r - 2) (Fermat, as fr.c), Montgomery in and
   out (S8 U1, D167). The inverse of 0 is 0: the kernel does not refuse 0.
   OUT can be A; TMP is not A. */
static int part_fr_inv(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return put_uleb(s, 0) &&
         pow_chain(s, *kernel + KERNEL_MUL, element(0, 0), element(2, 0), element(1, 0), fr_r_minus(2)) &&
         put_byte(s, OP_END);
}

/* roots (W): the work block of the NTT kernels (S8 U1, D167). Entry s at W
   + 64 s is the primitive 2^s-th root of 1 in Montgomery form, s = 0 .. 28;
   4 scratch elements follow at W + 1856 (2112 bytes in all). Entry 28 is
   (5 R)^((r - 1) >> 28) and entry s - 1 is entry s squared (zk_fr_root of
   fr.c). 5 R is mul (5, R^2): no root immediate and no data segment. */
static int part_fr_roots(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot g = element(0, ROOTS_SCRATCH), t = element(0, ROOTS_SCRATCH + 1u);
  unsigned k;
  int ok = put_uleb(s, 0) && store_element(s, t, fr_small(FR_GENERATOR)) && store_element(s, g, fr_r_squared()) &&
           call3(s, mul, g, t, g) &&
           pow_chain(s, mul, element(0, FR_TWO_ADICITY), t, g, fr_shr_adicity(fr_r_minus(1)));
  for (k = FR_TWO_ADICITY; k > 0 && ok; k--) ok = call3(s, mul, element(0, k - 1u), element(0, k), element(0, k));
  return ok && put_byte(s, OP_END);
}

/* x := x^5 with TMP (sbox). */
static int sbox_at(Sink *s, uint32_t mul, Slot x, Slot tmp) {
  return call3(s, mul, tmp, x, x) && call3(s, mul, tmp, tmp, tmp) && call3(s, mul, x, x, tmp);
}

/* The external matrix (FULL) or the internal matrix on the state at local 0,
   with the sum in the scratch at local 1. */
static int linear_at(Sink *s, uint32_t add, int full) {
  Slot sum = {1, PERM_SUM};
  int ok = call3(s, add, sum, element(0, 0), element(0, 1)) && call3(s, add, sum, sum, element(0, 2)) &&
           call3(s, add, element(0, 0), element(0, 0), sum) && call3(s, add, element(0, 1), element(0, 1), sum);
  return ok && (full || call3(s, add, element(0, 2), element(0, 2), element(0, 2))) &&
         call3(s, add, element(0, 2), element(0, 2), sum);
}

/* The 4 external rounds with the round constants FIRST .. FIRST + 11. */
static int external_rounds_at(Sink *s, const uint32_t *kernel, unsigned first) {
  Slot c = {1, PERM_CONST};
  Slot tmp = {1, PERM_TMP};
  unsigned k;
  int ok = 1;
  for (k = 0; k < POSEIDON2_HALF_F * POSEIDON2_T && ok; k++)
    ok = store_element(s, c, poseidon2_round_constant(first + k)) &&
         call3(s, *kernel + KERNEL_ADD, element(0, k % POSEIDON2_T), element(0, k % POSEIDON2_T), c) &&
         sbox_at(s, *kernel + KERNEL_MUL, element(0, k % POSEIDON2_T), tmp) &&
         (k % POSEIDON2_T != POSEIDON2_T - 1u || linear_at(s, *kernel + KERNEL_ADD, 1));
  return ok;
}

/* permute: to Montgomery form (mul by R^2), the initial external matrix, 4
   external rounds, 56 internal rounds, 4 external rounds, from Montgomery
   form (mul by 1). */
static int part_permute(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot c = {1, PERM_CONST};
  Slot tmp = {1, PERM_TMP};
  Fr one = {{1}};
  unsigned external = POSEIDON2_HALF_F * POSEIDON2_T;
  unsigned i;
  int ok = put_uleb(s, 0) && store_element(s, c, fr_r_squared());
  for (i = 0; i < POSEIDON2_T && ok; i++) ok = call3(s, *kernel + KERNEL_MUL, element(0, i), element(0, i), c);
  ok = ok && linear_at(s, *kernel + KERNEL_ADD, 1) && external_rounds_at(s, kernel, 0);
  for (i = 0; i < POSEIDON2_ROUNDS_P && ok; i++)
    ok = store_element(s, c, poseidon2_round_constant(external + i)) &&
         call3(s, *kernel + KERNEL_ADD, element(0, 0), element(0, 0), c) &&
         sbox_at(s, *kernel + KERNEL_MUL, element(0, 0), tmp) && linear_at(s, *kernel + KERNEL_ADD, 0);
  ok = ok && external_rounds_at(s, kernel, external + POSEIDON2_ROUNDS_P) && store_element(s, c, one);
  for (i = 0; i < POSEIDON2_T && ok; i++) ok = call3(s, *kernel + KERNEL_MUL, element(0, i), element(0, i), c);
  return ok && put_byte(s, OP_END);
}

/* Pushes word I of the current block: words[k + I]. */
static int stream_word(Sink *s, unsigned i) {
  return op2(s, OP_LOCAL_GET, HASH_WORDS) && op2(s, OP_LOCAL_GET, HASH_K) && i64_const(s, 3) &&
         put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64) &&
         memarg(s, OP_I64_LOAD, i);
}

/* hash: blocks := n = 0 ? 1 : n / 2 + n % 2; the state (at the scratch) is
   0, 0, tag * 2^64 + n; for each block, words k and k + 1 (when below n) add
   into the rate, then permute; out := element 0. */
static int part_hash(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Fr zero = {{0}};
  Slot word = {HASH_SCRATCH, HASH_WORD};
  Slot perm = {HASH_SCRATCH, HASH_PERM};
  unsigned i;
  int ok = i64_locals(s, HASH_W + 1u - HASH_BLOCKS) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, HASH_N) &&
           i64_const(s, 1) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_GET, HASH_N) && i64_const(s, 1) &&
           put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, HASH_N) &&
           put_byte(s, OP_I64_EQZ) && put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, HASH_BLOCKS) &&
           store_element(s, word, zero);
  for (i = 0; i < POSEIDON2_T && ok; i++) ok = store_element(s, element(HASH_SCRATCH, i), zero);
  ok = ok && store_split(s, HASH_SCRATCH, 16, HASH_N) && store_split(s, HASH_SCRATCH, 18, HASH_TAG) &&
       put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY);
  for (i = 0; i < 2 && ok; i++)
    ok = op2(s, OP_LOCAL_GET, HASH_K) && i64_const(s, i) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, HASH_N) &&
         put_byte(s, OP_I64_LT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && stream_word(s, i) &&
         op2(s, OP_LOCAL_SET, HASH_W) && store_split(s, HASH_SCRATCH, HASH_WORD / 8u, HASH_W) &&
         call3(s, *kernel + KERNEL_ADD, element(HASH_SCRATCH, i), element(HASH_SCRATCH, i), word) &&
         put_byte(s, OP_END);
  ok = ok && slot_addr(s, element(HASH_SCRATCH, 0)) && slot_addr(s, perm) &&
       op2(s, OP_CALL, *kernel + KERNEL_PERMUTE) && op2(s, OP_LOCAL_GET, HASH_K) && i64_const(s, 2) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, HASH_K) && op2(s, OP_LOCAL_GET, HASH_BLOCKS) &&
       i64_const(s, 1) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_LT_U) && op2(s, OP_BR_IF, 0) &&
       put_byte(s, OP_END);
  for (i = 0; i < FR_LIMBS && ok; i++)
    ok = base_of(s, HASH_OUT) && load_at(s, HASH_SCRATCH, i) && memarg(s, OP_I64_STORE, i);
  return ok && put_byte(s, OP_END);
}

/* The locals of merkle: the parameters (words, n, out, scratch), then the
   leaves left, the leaf count, the level d, the stack slot address, the leaf
   address and a word. */
enum { MERKLE_WORDS, MERKLE_N, MERKLE_OUT, MERKLE_SCRATCH, MERKLE_LEFT, MERKLE_COUNT, MERKLE_D, MERKLE_TOP, MERKLE_AT, MERKLE_W };

/* The scratch of merkle, in words: the scratch of hash, the pair l, r (r is
   cur) and the stack of 17 full subtrees, 4 words each. */
enum { MERKLE_LEVELS = 16, MERKLE_TAG = 3, MERKLE_PAIR = HASH_BYTES / 8, MERKLE_CUR = MERKLE_PAIR + FR_WORDS };
enum { MERKLE_STACK = MERKLE_PAIR + 2 * FR_WORDS, MERKLE_BYTES = 8 * (MERKLE_STACK + FR_WORDS * (MERKLE_LEVELS + 1)) };

/* Words TO .. TO + 3 of the block at local L := words FROM .. FROM + 3 of
   the block at local M. */
static int copy_words(Sink *s, uint32_t l, uint32_t to, uint32_t m, uint32_t from) {
  unsigned w;
  int ok = 1;
  for (w = 0; w < FR_WORDS && ok; w++) ok = base_of(s, l) && load_at(s, m, from + w) && memarg(s, OP_I64_STORE, to + w);
  return ok;
}

/* Words AT .. AT + 3 of the merkle scratch := V. */
static int store_words(Sink *s, uint32_t at, const uint64_t v[FR_WORDS]) {
  unsigned w;
  int ok = 1;
  for (w = 0; w < FR_WORDS && ok; w++) ok = base_of(s, MERKLE_SCRATCH) && i64_const(s, v[w]) && memarg(s, OP_I64_STORE, at + w);
  return ok;
}

/* TOP := scratch + 32 d: stack slot d is at word MERKLE_STACK of TOP. */
static int stack_top(Sink *s) {
  return op2(s, OP_LOCAL_GET, MERKLE_SCRATCH) && op2(s, OP_LOCAL_GET, MERKLE_D) && i64_const(s, 5) &&
         put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, MERKLE_TOP);
}

/* local L := local L + V, modulo 2^64. */
static int bump(Sink *s, uint32_t l, uint64_t v) {
  return op2(s, OP_LOCAL_GET, l) && i64_const(s, v) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, l);
}

/* cur := node(l, r) = hash 3 over the 8 pair words, joined into 4 words. */
static int merkle_node(Sink *s, uint32_t kernel) {
  Slot pair = {MERKLE_SCRATCH, 8u * MERKLE_PAIR};
  unsigned w;
  int ok = i64_const(s, MERKLE_TAG) && slot_addr(s, pair) && i64_const(s, 2u * FR_WORDS) &&
           op2(s, OP_LOCAL_GET, MERKLE_OUT) && op2(s, OP_LOCAL_GET, MERKLE_SCRATCH) &&
           op2(s, OP_CALL, kernel + KERNEL_HASH);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = base_of(s, MERKLE_SCRATCH) && join(s, MERKLE_OUT, 2u * w) && memarg(s, OP_I64_STORE, MERKLE_CUR + w);
  return ok;
}

/* merkle: the root of the Merkle tree of 16 levels (eval.c reduce_merkle).
   WORDS is the FreeMon Digest chain: per leaf the word 1 then 4 words, at
   the end 0 (n = 5L + 1, L at most 2^16). Per leaf: cur := the leaf; while
   bit d of count is 1, cur := node(stack[d], cur), d += 1; stack[d] := cur.
   Then, for count below 2^16, cur := z_0 and, at each level h below 16, cur
   := node(stack[h], cur) when bit h of count is 1, else node(cur, z_h). At
   count 2^16, cur is stack[16]. OUT := the limbs of cur. node(l, r) = hash 3
   over the 4 words of l then of r; z_0 = 0, z_h+1 = node(z_h, z_h), from
   poseidon2_hash at emit time. */
static int part_merkle(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint64_t zero[MERKLE_LEVELS][FR_WORDS] = {{0}};
  uint64_t pair[2 * FR_WORDS];
  Fr digest;
  unsigned h;
  unsigned w;
  int ok;
  for (h = 0; h + 1u < MERKLE_LEVELS; h++) {
    memcpy(pair, zero[h], sizeof zero[h]);
    memcpy(pair + FR_WORDS, zero[h], sizeof zero[h]);
    poseidon2_hash(MERKLE_TAG, pair, 2u * FR_WORDS, &digest);
    fr_to_words(&digest, zero[h + 1u]);
  }
  ok = i64_locals(s, MERKLE_W + 1u - MERKLE_LEFT) && op2(s, OP_LOCAL_GET, MERKLE_N) && i64_const(s, 1u + FR_WORDS) &&
       put_byte(s, OP_I64_DIV_U) && op2(s, OP_LOCAL_SET, MERKLE_LEFT) && op2(s, OP_LOCAL_GET, MERKLE_WORDS) &&
       i64_const(s, 8) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, MERKLE_AT) && put_byte(s, OP_BLOCK) &&
       put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, MERKLE_LEFT) &&
       put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 1) && copy_words(s, MERKLE_SCRATCH, MERKLE_CUR, MERKLE_AT, 0) &&
       i64_const(s, 0) && op2(s, OP_LOCAL_SET, MERKLE_D) && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) &&
       put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, MERKLE_COUNT) &&
       op2(s, OP_LOCAL_GET, MERKLE_D) && put_byte(s, OP_I64_SHR_U) && i64_const(s, 1) && put_byte(s, OP_I64_AND) &&
       put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 1) && stack_top(s) &&
       copy_words(s, MERKLE_SCRATCH, MERKLE_PAIR, MERKLE_TOP, MERKLE_STACK) && merkle_node(s, *kernel) &&
       bump(s, MERKLE_D, 1) && op2(s, OP_BR, 0) && put_byte(s, OP_END) && put_byte(s, OP_END) && stack_top(s) &&
       copy_words(s, MERKLE_TOP, MERKLE_STACK, MERKLE_SCRATCH, MERKLE_CUR) && bump(s, MERKLE_COUNT, 1) &&
       bump(s, MERKLE_LEFT, ~(uint64_t)0) && bump(s, MERKLE_AT, 8u * (1u + FR_WORDS)) && op2(s, OP_BR, 0) &&
       put_byte(s, OP_END) && put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, MERKLE_COUNT) &&
       i64_const(s, (uint64_t)1 << MERKLE_LEVELS) && put_byte(s, OP_I64_LT_U) && put_byte(s, OP_IF) &&
       put_byte(s, TYPE_EMPTY) && store_words(s, MERKLE_CUR, zero[0]);
  for (h = 0; h < MERKLE_LEVELS && ok; h++)
    ok = op2(s, OP_LOCAL_GET, MERKLE_COUNT) && i64_const(s, h) && put_byte(s, OP_I64_SHR_U) && i64_const(s, 1) &&
         put_byte(s, OP_I64_AND) && put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         copy_words(s, MERKLE_SCRATCH, MERKLE_PAIR, MERKLE_SCRATCH, MERKLE_STACK + FR_WORDS * h) &&
         put_byte(s, OP_ELSE) && copy_words(s, MERKLE_SCRATCH, MERKLE_PAIR, MERKLE_SCRATCH, MERKLE_CUR) &&
         store_words(s, MERKLE_CUR, zero[h]) && put_byte(s, OP_END) && merkle_node(s, *kernel);
  ok = ok && put_byte(s, OP_END);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = load_at(s, MERKLE_SCRATCH, MERKLE_CUR + w) && op2(s, OP_LOCAL_SET, MERKLE_W) &&
         store_split(s, MERKLE_OUT, 2u * w, MERKLE_W);
  return ok && put_byte(s, OP_END);
}

/* The kernel stmt: local := alloc(bytes + 64), the scratch, with OUT at
   word bytes / 8; call hash (counter, expr, n, OUT, scratch) or, for counter
   0, merkle (expr, n, OUT, scratch); local := the Digest block [0, w0, 0, w1,
   0, w2, 0, w3, 0], word w = limbs 2w and 2w + 1 of OUT. The block address
   waits in T + 2. */
static int emit_kernel(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth) {
  int merkle = st->counter == 0;
  uint32_t bytes = merkle ? MERKLE_BYTES : HASH_BYTES;
  uint32_t k;
  int ok = i32_const(s, bytes + 64u) && op2(s, OP_CALL, 0) && op2(s, OP_LOCAL_SET, st->local) &&
           (merkle || i64_const(s, st->counter)) && emit_expr(s, st->expr, t, depth + 1u) &&
           emit_expr(s, st->fields[0], t, depth + 1u) && op2(s, OP_LOCAL_GET, st->local) && i64_const(s, bytes) &&
           put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, st->local) &&
           op2(s, OP_CALL, kernel + (merkle ? KERNEL_MERKLE : KERNEL_HASH)) &&
           i32_const(s, 8u * (2u * FR_WORDS + 1u)) && op2(s, OP_CALL, 0) && op2(s, OP_LOCAL_SET, t + 2u);
  for (k = 0; k < 2u * FR_WORDS + 1u && ok; k++)
    ok = base_of(s, t + 2u) && (k % 2u == 0 ? i64_const(s, 0) : join(s, st->local, bytes / 8u + k - 1u)) &&
         memarg(s, OP_I64_STORE, k);
  return ok && op2(s, OP_LOCAL_GET, t + 2u) && op2(s, OP_LOCAL_SET, st->local);
}

/* Traps unless the stream entry has N input words. */
static int count_guard(Sink *s, uint64_t n) {
  return op2(s, OP_LOCAL_GET, 0) && i64_const(s, n) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END);
}

/* The SHA-512 kernel (S4 U5, FIPS 180-4 6.4 with the padding of 5.1.2):
   sha512 (bytes, n, out, scratch): OUT gets the 64 digest bytes of the N
   bytes at BYTES. The full blocks are read in place; SCRATCH (256 bytes)
   gets the last 1 or 2 blocks: the tail of the message, 0x80, the zeros
   and the bit length. A message word is big endian: an i64.load and a
   byte swap. K and H(0) come from src/front/sha512.c, one source. The 80
   rounds are unrolled: round t names a .. h by the locals SHA_V + (i - t)
   mod 8, so no round moves a word, and W_t is in local SHA_W + t mod 16.
   The locals: the parameters, the full block count, the block count, the
   block index, the block address, T1, a temporary, H, a .. h and W. */
enum { SHA_BYTES, SHA_N, SHA_OUT, SHA_SCRATCH, SHA_FULL, SHA_BLOCKS, SHA_K, SHA_AT, SHA_T1, SHA_X, SHA_H };
enum { SHA_V = SHA_H + 8, SHA_W = SHA_V + 8, SHA_LOCALS = SHA_W + 16 };

/* The rotate amounts of Sigma0 and Sigma1 (4.10, 4.11), then of sigma0 and
   sigma1 (4.12, 4.13; there the third amount is a shift). */
static const unsigned sha_rotations[4][3] = {{28, 34, 39}, {14, 18, 41}, {1, 8, 7}, {19, 61, 6}};

/* A byte load or store at offset 0 (the alignment is 2^0). */
static int memarg8(Sink *s, unsigned op) {
  return put_byte(s, op) && put_uleb(s, 0) && put_uleb(s, 0);
}

/* Pushes n mod 128, the byte count of the message tail. */
static int sha_tail(Sink *s) {
  return op2(s, OP_LOCAL_GET, SHA_N) && i64_const(s, 127) && put_byte(s, OP_I64_AND);
}

/* Pushes Sigma0, Sigma1 (K = 0, 1), sigma0 or sigma1 (K = 2, 3) of local L. */
static int sha_sigma(Sink *s, unsigned k, uint32_t l) {
  unsigned i;
  int ok = 1;
  for (i = 0; i < 3 && ok; i++)
    ok = op2(s, OP_LOCAL_GET, l) && i64_const(s, sha_rotations[k][i]) &&
         put_byte(s, k >= 2 && i == 2 ? OP_I64_SHR_U : OP_I64_ROTR) && (i == 0 || put_byte(s, OP_I64_XOR));
  return ok;
}

/* Pops x, pushes x with its 8 bytes in the reverse order. SHA_X is the
   temporary. */
static int byte_swap(Sink *s) {
  static const uint64_t masks[2] = {0x00FF00FF00FF00FFu, 0x0000FFFF0000FFFFu};
  unsigned i;
  int ok = 1;
  for (i = 0; i < 2 && ok; i++)
    ok = op2(s, OP_LOCAL_TEE, SHA_X) && i64_const(s, masks[i]) && put_byte(s, OP_I64_AND) && i64_const(s, 8u << i) &&
         put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, SHA_X) && i64_const(s, 8u << i) && put_byte(s, OP_I64_SHR_U) &&
         i64_const(s, masks[i]) && put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_OR);
  return ok && i64_const(s, 32) && put_byte(s, OP_I64_ROTR);
}

/* The local of the working word I (a = 0 .. h = 7) in round T. */
static uint32_t sha_v(unsigned i, unsigned t) {
  return SHA_V + (i + 8u - t % 8u) % 8u;
}

/* Round T (6.4.2 step 3): W_t from the schedule when t >= 16, then T1,
   d := d + T1 and h := T1 + T2. Ch is g ^ (e & (f ^ g)); Maj is
   (a & b) | (c & (a | b)). */
static int sha_round(Sink *s, unsigned t) {
  uint32_t w = SHA_W + t % 16u;
  int ok = t < 16u || (sha_sigma(s, 3, SHA_W + (t - 2u) % 16u) && op2(s, OP_LOCAL_GET, SHA_W + (t - 7u) % 16u) &&
                       put_byte(s, OP_I64_ADD) && sha_sigma(s, 2, SHA_W + (t - 15u) % 16u) && put_byte(s, OP_I64_ADD) &&
                       op2(s, OP_LOCAL_GET, w) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, w));
  ok = ok && op2(s, OP_LOCAL_GET, sha_v(7, t)) && sha_sigma(s, 1, sha_v(4, t)) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, sha_v(6, t)) && op2(s, OP_LOCAL_GET, sha_v(4, t)) && op2(s, OP_LOCAL_GET, sha_v(5, t)) &&
       op2(s, OP_LOCAL_GET, sha_v(6, t)) && put_byte(s, OP_I64_XOR) && put_byte(s, OP_I64_AND) &&
       put_byte(s, OP_I64_XOR) && put_byte(s, OP_I64_ADD) && i64_const(s, sha512_round_constant(t)) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, w) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, SHA_T1) &&
       op2(s, OP_LOCAL_GET, sha_v(3, t)) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, sha_v(3, t)) &&
       op2(s, OP_LOCAL_GET, SHA_T1) && sha_sigma(s, 0, sha_v(0, t)) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, sha_v(0, t)) && op2(s, OP_LOCAL_GET, sha_v(1, t)) && put_byte(s, OP_I64_AND) &&
       op2(s, OP_LOCAL_GET, sha_v(2, t)) && op2(s, OP_LOCAL_GET, sha_v(0, t)) && op2(s, OP_LOCAL_GET, sha_v(1, t)) &&
       put_byte(s, OP_I64_OR) && put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_OR) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_SET, sha_v(7, t));
  return ok;
}

/* The steps: zero the scratch; copy the tail bytes; 0x80 after them; the
   block count (one more block when the tail is 112 bytes or more: no room
   for the 16 length bytes); the bit length, big endian, at the end of the
   last block; H := H(0); per block (in place, then in the scratch) load W,
   80 rounds, H := H + a .. h; OUT := H, big endian. */
static int part_sha512(Sink *s, const void *arg) {
  unsigned i;
  int ok = i64_locals(s, SHA_LOCALS - SHA_FULL) && op2(s, OP_LOCAL_GET, SHA_N) && i64_const(s, 7) &&
           put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, SHA_FULL);
  (void)arg;
  for (i = 0; i < 32 && ok; i++) ok = base_of(s, SHA_SCRATCH) && i64_const(s, 0) && memarg(s, OP_I64_STORE, i);
  ok = ok && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) &&
       op2(s, OP_LOCAL_GET, SHA_X) && sha_tail(s) && put_byte(s, OP_I64_GE_U) && op2(s, OP_BR_IF, 1) &&
       op2(s, OP_LOCAL_GET, SHA_SCRATCH) && op2(s, OP_LOCAL_GET, SHA_X) && put_byte(s, OP_I64_ADD) &&
       put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, SHA_BYTES) && op2(s, OP_LOCAL_GET, SHA_FULL) &&
       i64_const(s, 7) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, SHA_X) &&
       put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64) && memarg8(s, OP_I64_LOAD8_U) &&
       memarg8(s, OP_I64_STORE8) && op2(s, OP_LOCAL_GET, SHA_X) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_SET, SHA_X) && op2(s, OP_BR, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
  ok = ok && op2(s, OP_LOCAL_GET, SHA_SCRATCH) && sha_tail(s) && put_byte(s, OP_I64_ADD) &&
       put_byte(s, OP_I32_WRAP_I64) && i64_const(s, 0x80) && memarg8(s, OP_I64_STORE8) &&
       op2(s, OP_LOCAL_GET, SHA_FULL) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) && sha_tail(s) &&
       i64_const(s, 112) && put_byte(s, OP_I64_GE_U) && put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_SET, SHA_BLOCKS) && op2(s, OP_LOCAL_GET, SHA_SCRATCH) && op2(s, OP_LOCAL_GET, SHA_BLOCKS) &&
       op2(s, OP_LOCAL_GET, SHA_FULL) && put_byte(s, OP_I64_SUB) && i64_const(s, 7) && put_byte(s, OP_I64_SHL) &&
       put_byte(s, OP_I64_ADD) && i64_const(s, 16) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, SHA_AT) &&
       base_of(s, SHA_AT) && op2(s, OP_LOCAL_GET, SHA_N) && i64_const(s, 61) && put_byte(s, OP_I64_SHR_U) &&
       byte_swap(s) && memarg(s, OP_I64_STORE, 0) && base_of(s, SHA_AT) && op2(s, OP_LOCAL_GET, SHA_N) &&
       i64_const(s, 3) && put_byte(s, OP_I64_SHL) && byte_swap(s) && memarg(s, OP_I64_STORE, 1);
  for (i = 0; i < 8 && ok; i++) ok = i64_const(s, sha512_initial_hash(i)) && op2(s, OP_LOCAL_SET, SHA_H + i);
  ok = ok && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, SHA_BYTES) &&
       op2(s, OP_LOCAL_GET, SHA_K) && i64_const(s, 7) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, SHA_SCRATCH) && op2(s, OP_LOCAL_GET, SHA_K) && op2(s, OP_LOCAL_GET, SHA_FULL) &&
       put_byte(s, OP_I64_SUB) && i64_const(s, 7) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, SHA_K) && op2(s, OP_LOCAL_GET, SHA_FULL) && put_byte(s, OP_I64_LT_U) &&
       put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, SHA_AT);
  for (i = 0; i < 16 && ok; i++) ok = load_at(s, SHA_AT, i) && byte_swap(s) && op2(s, OP_LOCAL_SET, SHA_W + i);
  for (i = 0; i < 8 && ok; i++) ok = op2(s, OP_LOCAL_GET, SHA_H + i) && op2(s, OP_LOCAL_SET, SHA_V + i);
  for (i = 0; i < 80 && ok; i++) ok = sha_round(s, i);
  for (i = 0; i < 8 && ok; i++)
    ok = op2(s, OP_LOCAL_GET, SHA_H + i) && op2(s, OP_LOCAL_GET, SHA_V + i) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, SHA_H + i);
  ok = ok && op2(s, OP_LOCAL_GET, SHA_K) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, SHA_K) &&
       op2(s, OP_LOCAL_GET, SHA_BLOCKS) && put_byte(s, OP_I64_LT_U) && op2(s, OP_BR_IF, 0) && put_byte(s, OP_END);
  for (i = 0; i < 8 && ok; i++)
    ok = base_of(s, SHA_OUT) && op2(s, OP_LOCAL_GET, SHA_H + i) && byte_swap(s) && memarg(s, OP_I64_STORE, i);
  return ok && put_byte(s, OP_END);
}

/* p2perm: the state at h = 8n, the scratch at h + 192, the block [12, the 12
   words] at h + 384. Input word q is limbs 2q and 2q + 1 of the state. */
static int part_test_permute(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot scratch = {1, 192};
  Slot block = {1, 384};
  unsigned q;
  int ok = i64_locals(s, 2) && count_guard(s, 12) && heap_local(s);
  for (q = 0; q < 12 && ok; q++)
    ok = i32_const(s, 0) && memarg(s, OP_I64_LOAD, q) && op2(s, OP_LOCAL_SET, 2) && store_split(s, 1, 2u * q, 2);
  ok = ok && slot_addr(s, element(1, 0)) && slot_addr(s, scratch) && op2(s, OP_CALL, *kernel + KERNEL_PERMUTE) &&
       base_of(s, 1) && i64_const(s, 12) && memarg(s, OP_I64_STORE, 48);
  for (q = 0; q < 12 && ok; q++) ok = base_of(s, 1) && join(s, 1, 2u * q) && memarg(s, OP_I64_STORE, 49u + q);
  return ok && slot_addr(s, block) && put_byte(s, OP_END);
}

/* p2hash: [tag, w_1 .. w_m] -> the scratch at h = 8n, the digest at h + 448,
   the block [4, the 4 words] at h + 512. */
static int part_test_hash(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot digest = {1, 448};
  Slot block = {1, 512};
  unsigned w;
  int ok = i64_locals(s, 1) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) &&
           put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END) && heap_local(s) &&
           i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && i64_const(s, 8) && op2(s, OP_LOCAL_GET, 0) &&
           i64_const(s, 1) && put_byte(s, OP_I64_SUB) && slot_addr(s, digest) && op2(s, OP_LOCAL_GET, 1) &&
           op2(s, OP_CALL, *kernel + KERNEL_HASH) && base_of(s, 1) && i64_const(s, 4) && memarg(s, OP_I64_STORE, 64);
  for (w = 0; w < FR_WORDS && ok; w++) ok = base_of(s, 1) && join(s, 1, 56u + 2u * w) && memarg(s, OP_I64_STORE, 65u + w);
  return ok && slot_addr(s, block) && put_byte(s, OP_END);
}

/* ops: [a, b, k] -> the block [3, a xor b, a and b, a rotr k] at h = 24. */
static int part_test_ops(Sink *s, const void *arg) {
  static const unsigned ops[3] = {OP_I64_XOR, OP_I64_AND, OP_I64_ROTR};
  unsigned i;
  int ok = i64_locals(s, 1) && count_guard(s, 3) && heap_local(s) && base_of(s, 1) && i64_const(s, 3) &&
           memarg(s, OP_I64_STORE, 0);
  (void)arg;
  for (i = 0; i < 3 && ok; i++)
    ok = base_of(s, 1) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && i32_const(s, 0) &&
         memarg(s, OP_I64_LOAD, 1u + i / 2u) && put_byte(s, ops[i]) && memarg(s, OP_I64_STORE, 1u + i);
  return ok && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* The SHA-512 kernel in the kernel test module (sha512 is the next one). */
enum { KERNEL_TEST_SHA512 = KERNEL_MERKLE + 3 };

/* sha512: [n, w_1 .. w_m] (the n bytes, 8 per word, little endian; n <= 8m,
   else a trap) -> the scratch at h = 8(m + 1), the digest at h + 256, the
   block [8, the 8 digest words in the same byte order] at h + 320. */
static int part_test_sha512(Sink *s, const void *arg) {
  Slot digest = {1, 256};
  Slot block = {1, 320};
  unsigned w;
  int ok = i64_locals(s, 1) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) &&
           put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END) && heap_local(s) &&
           i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 8) &&
           put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
           put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END) && i64_const(s, 8) && i32_const(s, 0) &&
           memarg(s, OP_I64_LOAD, 0) && slot_addr(s, digest) && op2(s, OP_LOCAL_GET, 1) &&
           op2(s, OP_CALL, KERNEL_TEST_SHA512) && base_of(s, 1) && i64_const(s, 8) && memarg(s, OP_I64_STORE, 40);
  (void)arg;
  for (w = 0; w < 8 && ok; w++) ok = base_of(s, 1) && load_at(s, 1, 32u + w) && memarg(s, OP_I64_STORE, 41u + w);
  return ok && slot_addr(s, block) && put_byte(s, OP_END);
}

/* The Ed25519 verify kernel (S4 U5, RFC 8032 5.1.7, the mirror of
   src/front/ed25519.c): a field element is 16 signed i64 limbs of 16 bits
   (128 bytes), a point is x, y, z, t (512 bytes), a bit is an i64 0 or 1.
   Every parameter is an i64 address. The functions are numbered from
   EdIndex.ed in the order of the ED_ enum, and verify calls the SHA-512
   kernel at EdIndex.sha512: a module places them by the ARG. */
typedef struct {
  uint32_t ed;
  uint32_t sha512;
} EdIndex;

/* The byte offsets of the coordinates of a point. */
enum { ED_X = 0, ED_Y = 128, ED_Z = 256, ED_T = 384 };

/* A three-address step: F (o, a, b). */
typedef struct {
  unsigned f;
  Slot o, a, b;
} EdStep;

static Slot ed_at(uint32_t l, uint32_t bytes) {
  Slot at = {l, bytes};
  return at;
}

/* Calls the kernel function F (out, a, b, c). */
static int call4(Sink *s, uint32_t f, Slot out, Slot a, Slot b, Slot c) {
  return slot_addr(s, out) && slot_addr(s, a) && slot_addr(s, b) && slot_addr(s, c) && op2(s, OP_CALL, f);
}

/* Runs the N steps of STEPS in order. */
static int ed_steps(Sink *s, const EdIndex *x, const EdStep *steps, size_t n) {
  size_t i;
  int ok = 1;
  for (i = 0; i < n && ok; i++) ok = call3(s, x->ed + steps[i].f, steps[i].o, steps[i].a, steps[i].b);
  return ok;
}

/* Pushes local L op the constant V. */
static int ed_get_op(Sink *s, uint32_t l, uint64_t v, unsigned op) {
  return op2(s, OP_LOCAL_GET, l) && i64_const(s, v) && put_byte(s, op);
}

/* Opens a block, a loop or an if (OP) with no result. */
static int ed_open(Sink *s, unsigned op) {
  return put_byte(s, op) && put_byte(s, TYPE_EMPTY);
}

/* Traps when the i32 on the stack is not 0. */
static int ed_trap_if(Sink *s) {
  return ed_open(s, OP_IF) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END);
}

/* Stores the N words at FROM to TO. */
static int ed_copy(Sink *s, Slot to, Slot from, unsigned n) {
  unsigned k;
  int ok = 1;
  for (k = 0; k < n && ok; k++)
    ok = base_of(s, to.local) && load_at(s, from.local, from.bytes / 8u + k) &&
         memarg(s, OP_I64_STORE, to.bytes / 8u + k);
  return ok;
}

/* Stores the limbs of the curve constant WHICH at AT. */
static int ed_store_const(Sink *s, Slot at, unsigned which) {
  unsigned k;
  int ok = 1;
  for (k = 0; k < 16 && ok; k++)
    ok = base_of(s, at.local) && i64_const(s, ed25519_constant(which, k)) &&
         memarg(s, OP_I64_STORE, at.bytes / 8u + k);
  return ok;
}

/* Stores the field element V (below 2^16) at AT. */
static int ed_store_small(Sink *s, Slot at, uint64_t v) {
  unsigned k;
  int ok = 1;
  for (k = 0; k < 16 && ok; k++)
    ok = base_of(s, at.local) && i64_const(s, k == 0 ? v : 0) && memarg(s, OP_I64_STORE, at.bytes / 8u + k);
  return ok;
}

/* carry (o): one carry pass of fe_carry over the 16 limbs of O (limb i
   keeps its low 16 bits; the carry of limb 15 goes to limb 0 times 38).
   Locals: O, the limbs, the carry. */
enum { EDC_L = 1, EDC_C = EDC_L + 16 };

static int part_ed_carry(Sink *s, const void *arg) {
  unsigned i;
  int ok = i64_locals(s, 17);
  (void)arg;
  for (i = 0; i < 16 && ok; i++) ok = load_at(s, 0, i) && op2(s, OP_LOCAL_SET, EDC_L + i);
  for (i = 0; i < 16 && ok; i++) {
    unsigned next = EDC_L + (i + 1u) % 16u;
    ok = ed_get_op(s, EDC_L + i, 65536, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, EDC_L + i) && i64_const(s, 16) &&
         put_byte(s, OP_I64_SHR_S) && op2(s, OP_LOCAL_SET, EDC_C) && op2(s, OP_LOCAL_GET, next) &&
         ed_get_op(s, EDC_C, 1, OP_I64_SUB) && (i < 15u || (i64_const(s, 38) && put_byte(s, OP_I64_MUL))) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, next) && op2(s, OP_LOCAL_GET, EDC_L + i) &&
         ed_get_op(s, EDC_C, 16, OP_I64_SHL) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, EDC_L + i);
  }
  for (i = 0; i < 16 && ok; i++) ok = base_of(s, 0) && op2(s, OP_LOCAL_GET, EDC_L + i) && memarg(s, OP_I64_STORE, i);
  return ok && put_byte(s, OP_END);
}

/* mul (o, a, b): O := A B mod p (fe_mul: the 31 product limbs, the top 15
   folded down times 38, then 2 carry passes; O may be A or B, as A and B
   are read first). Locals: the parameters, A, B, the product limbs T. */
enum { EDM_A = 3, EDM_B = EDM_A + 16, EDM_T = EDM_B + 16, EDM_LOCALS = EDM_T + 31 };

static int part_ed_mul(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  unsigned i;
  unsigned k;
  int ok = i64_locals(s, EDM_LOCALS - EDM_A);
  for (i = 0; i < 16 && ok; i++)
    ok = load_at(s, 1, i) && op2(s, OP_LOCAL_SET, EDM_A + i) && load_at(s, 2, i) && op2(s, OP_LOCAL_SET, EDM_B + i);
  for (k = 0; k < 31 && ok; k++) {
    unsigned lo = k < 16u ? 0 : k - 15u;
    unsigned hi = k < 16u ? k : 15u;
    for (i = lo; i <= hi && ok; i++)
      ok = op2(s, OP_LOCAL_GET, EDM_A + i) && op2(s, OP_LOCAL_GET, EDM_B + k - i) && put_byte(s, OP_I64_MUL) &&
           (i == lo || put_byte(s, OP_I64_ADD));
    ok = ok && op2(s, OP_LOCAL_SET, EDM_T + k);
  }
  for (i = 0; i < 15 && ok; i++)
    ok = op2(s, OP_LOCAL_GET, EDM_T + i) && ed_get_op(s, EDM_T + 16u + i, 38, OP_I64_MUL) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, EDM_T + i);
  for (i = 0; i < 16 && ok; i++) ok = base_of(s, 0) && op2(s, OP_LOCAL_GET, EDM_T + i) && memarg(s, OP_I64_STORE, i);
  return ok && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_CALL, x->ed + ED_CARRY) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_CALL, x->ed + ED_CARRY) && put_byte(s, OP_END);
}

/* add and sub (o, a, b): O := A op B limb by limb, no carry (fe_add,
   fe_sub; O may be A or B). */
static int ed_limbwise(Sink *s, unsigned op) {
  unsigned i;
  int ok = put_uleb(s, 0);
  for (i = 0; i < 16 && ok; i++)
    ok = base_of(s, 0) && load_at(s, 1, i) && load_at(s, 2, i) && put_byte(s, op) && memarg(s, OP_I64_STORE, i);
  return ok && put_byte(s, OP_END);
}

static int part_ed_add(Sink *s, const void *arg) {
  (void)arg;
  return ed_limbwise(s, OP_I64_ADD);
}

static int part_ed_sub(Sink *s, const void *arg) {
  (void)arg;
  return ed_limbwise(s, OP_I64_SUB);
}

/* pow2523 (o, a, tmp): O := A^((p - 5) / 8) (fe_pow2523: 251 squares,
   each but the second last one times A). TMP (128 bytes) holds the power,
   so O may be A. Locals: the parameters, J = the C index + 1. */
static int part_ed_pow2523(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  Slot tmp = ed_at(2, 0);
  int ok = i64_locals(s, 1) && ed_copy(s, tmp, ed_at(1, 0), 16) && i64_const(s, 251) && op2(s, OP_LOCAL_SET, 3) &&
           ed_open(s, OP_LOOP) && call3(s, x->ed + ED_MUL, tmp, tmp, tmp) && ed_get_op(s, 3, 2, OP_I64_NE) &&
           ed_open(s, OP_IF) && call3(s, x->ed + ED_MUL, tmp, tmp, ed_at(1, 0)) && put_byte(s, OP_END) &&
           ed_get_op(s, 3, 1, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, 3) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
           op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) && ed_copy(s, ed_at(0, 0), tmp, 16);
  return ok && put_byte(s, OP_END);
}

/* pack (out, a, tmp): the 32 bytes of A mod p at OUT (fe_pack: 3 carry
   passes, then 2 passes that subtract p when it does not borrow). TMP (128
   bytes) gets the carried copy. Locals: the parameters, T, M, the
   borrow. */
enum { EDP_T = 3, EDP_M = EDP_T + 16, EDP_BORROW = EDP_M + 16 };

static int part_ed_pack(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  unsigned pass;
  unsigned i;
  unsigned w;
  int ok = i64_locals(s, 33) && ed_copy(s, ed_at(2, 0), ed_at(1, 0), 16);
  for (i = 0; i < 3 && ok; i++) ok = op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, x->ed + ED_CARRY);
  for (i = 0; i < 16 && ok; i++) ok = load_at(s, 2, i) && op2(s, OP_LOCAL_SET, EDP_T + i);
  for (pass = 0; pass < 2 && ok; pass++) {
    for (i = 0; i < 16 && ok; i++) {
      uint64_t p = 0xFFFFu - (i == 0 ? 0x12u : 0) - (i == 15 ? 0x8000u : 0);
      ok = ed_get_op(s, EDP_T + i, p, OP_I64_SUB) &&
           (i == 0 || (ed_get_op(s, EDP_M + i - 1u, 16, OP_I64_SHR_S) && i64_const(s, 1) && put_byte(s, OP_I64_AND) &&
                       put_byte(s, OP_I64_SUB))) &&
           op2(s, OP_LOCAL_SET, EDP_M + i) &&
           (i == 0 || (ed_get_op(s, EDP_M + i - 1u, 0xFFFF, OP_I64_AND) && op2(s, OP_LOCAL_SET, EDP_M + i - 1u)));
    }
    ok = ok && ed_get_op(s, EDP_M + 15, 16, OP_I64_SHR_S) && i64_const(s, 1) && put_byte(s, OP_I64_AND) &&
         op2(s, OP_LOCAL_SET, EDP_BORROW);
    for (i = 0; i < 16 && ok; i++)
      ok = op2(s, OP_LOCAL_GET, EDP_M + i) && op2(s, OP_LOCAL_GET, EDP_T + i) && op2(s, OP_LOCAL_GET, EDP_BORROW) &&
           put_byte(s, OP_I64_EQZ) && put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, EDP_T + i);
  }
  for (w = 0; w < 4 && ok; w++) {
    ok = base_of(s, 0);
    for (i = 0; i < 4 && ok; i++)
      ok = ed_get_op(s, EDP_T + 4u * w + i, 0xFFFF, OP_I64_AND) &&
           (i == 0 || (i64_const(s, 16u * i) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_OR)));
    ok = ok && memarg(s, OP_I64_STORE, w);
  }
  return ok && put_byte(s, OP_END);
}

/* equal (a, b, tmp) -> bit: 1 when A = B mod p (the packed bytes match).
   TMP (192 bytes): the 2 packed values, then the pack scratch. */
static int part_ed_equal(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  unsigned w;
  int ok = put_uleb(s, 0) && call3(s, x->ed + ED_PACK, ed_at(2, 0), ed_at(0, 0), ed_at(2, 64)) &&
           call3(s, x->ed + ED_PACK, ed_at(2, 32), ed_at(1, 0), ed_at(2, 64));
  for (w = 0; w < 4 && ok; w++)
    ok = load_at(s, 2, w) && load_at(s, 2, 4u + w) && put_byte(s, OP_I64_XOR) && (w == 0 || put_byte(s, OP_I64_OR));
  return ok && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_END);
}

/* padd (o, p, q, tmp): O := P + Q (add-2008-hwcd-3 as point_add; O may be
   P or Q: the 4 writes of O come after every read). TMP (1280 bytes)
   holds a, b, c, d, t, e, f, g, h and 2d. */
enum {
  PADD_A = 0,
  PADD_B = 128,
  PADD_C = 256,
  PADD_D = 384,
  PADD_T = 512,
  PADD_E = 640,
  PADD_F = 768,
  PADD_G = 896,
  PADD_H = 1024,
  PADD_D2 = 1152
};

static int part_ed_padd(Sink *s, const void *arg) {
  static const EdStep steps[18] = {
    {ED_SUB, {3, PADD_A}, {1, ED_Y}, {1, ED_X}},     {ED_SUB, {3, PADD_T}, {2, ED_Y}, {2, ED_X}},
    {ED_MUL, {3, PADD_A}, {3, PADD_A}, {3, PADD_T}}, {ED_ADD, {3, PADD_B}, {1, ED_X}, {1, ED_Y}},
    {ED_ADD, {3, PADD_T}, {2, ED_X}, {2, ED_Y}},     {ED_MUL, {3, PADD_B}, {3, PADD_B}, {3, PADD_T}},
    {ED_MUL, {3, PADD_C}, {1, ED_T}, {2, ED_T}},     {ED_MUL, {3, PADD_C}, {3, PADD_C}, {3, PADD_D2}},
    {ED_MUL, {3, PADD_D}, {1, ED_Z}, {2, ED_Z}},     {ED_ADD, {3, PADD_D}, {3, PADD_D}, {3, PADD_D}},
    {ED_SUB, {3, PADD_E}, {3, PADD_B}, {3, PADD_A}}, {ED_SUB, {3, PADD_F}, {3, PADD_D}, {3, PADD_C}},
    {ED_ADD, {3, PADD_G}, {3, PADD_D}, {3, PADD_C}}, {ED_ADD, {3, PADD_H}, {3, PADD_B}, {3, PADD_A}},
    {ED_MUL, {0, ED_X}, {3, PADD_E}, {3, PADD_F}},   {ED_MUL, {0, ED_Y}, {3, PADD_H}, {3, PADD_G}},
    {ED_MUL, {0, ED_Z}, {3, PADD_G}, {3, PADD_F}},   {ED_MUL, {0, ED_T}, {3, PADD_E}, {3, PADD_H}}};
  return put_uleb(s, 0) && ed_store_const(s, ed_at(3, PADD_D2), ED25519_CONST_D2) && ed_steps(s, arg, steps, 18) &&
         put_byte(s, OP_END);
}

/* pmul (o, q, sc, tmp): O := [SC] Q, double and add from bit 255 of the
   32 bytes at SC down (point_mul). TMP (1792 bytes): the sum, then the
   padd scratch. Locals: the parameters, the bit index I. */
static int part_ed_pmul(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  Slot acc = ed_at(3, 0);
  Slot work = ed_at(3, 512);
  int ok = i64_locals(s, 1) && ed_store_small(s, ed_at(3, ED_X), 0) && ed_store_small(s, ed_at(3, ED_Y), 1) &&
           ed_store_small(s, ed_at(3, ED_Z), 1) && ed_store_small(s, ed_at(3, ED_T), 0) && i64_const(s, 255) &&
           op2(s, OP_LOCAL_SET, 4) && ed_open(s, OP_LOOP) && call4(s, x->ed + ED_PADD, acc, acc, acc, work) &&
           op2(s, OP_LOCAL_GET, 2) && ed_get_op(s, 4, 3, OP_I64_SHR_U) && put_byte(s, OP_I64_ADD) &&
           put_byte(s, OP_I32_WRAP_I64) && memarg8(s, OP_I64_LOAD8_U) && ed_get_op(s, 4, 7, OP_I64_AND) &&
           put_byte(s, OP_I64_SHR_U) && i64_const(s, 1) && put_byte(s, OP_I64_AND) && i64_const(s, 0) &&
           put_byte(s, OP_I64_NE) && ed_open(s, OP_IF) && call4(s, x->ed + ED_PADD, acc, acc, ed_at(1, 0), work) &&
           put_byte(s, OP_END) && ed_get_op(s, 4, 1, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, 4) &&
           i64_const(s, ~(uint64_t)0) && put_byte(s, OP_I64_NE) && op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) &&
           ed_copy(s, ed_at(0, 0), acc, 64);
  return ok && put_byte(s, OP_END);
}

/* decode (p, in, tmp) -> bit: P := the point of the 32 bytes at IN
   (point_decode, RFC 8032 5.1.3); the bit is 0 when y is not below p, when
   no square root exists or when x = 0 with the sign bit set (P is then
   some point: the caller ands the bit). TMP (1504 bytes) holds num, den,
   den2, den4, den6, t, chk, d, sqrt(-1), 0, the equal and pack scratch
   (192 bytes) and the packed bytes (32). Locals: the parameters, OK,
   SIGN. */
enum {
  DEC_NUM = 0,
  DEC_DEN = 128,
  DEC_DEN2 = 256,
  DEC_DEN4 = 384,
  DEC_DEN6 = 512,
  DEC_T = 640,
  DEC_CHK = 768,
  DEC_D = 896,
  DEC_SQRT_M1 = 1024,
  DEC_ZERO = 1152,
  DEC_EQ = 1280,
  DEC_CANON = 1472
};
enum { DEC_OK = 3, DEC_SIGN };

static int part_ed_decode(Sink *s, const void *arg) {
  static const EdStep roots[16] = {
    {ED_MUL, {2, DEC_NUM}, {0, ED_Y}, {0, ED_Y}},          {ED_MUL, {2, DEC_DEN}, {2, DEC_NUM}, {2, DEC_D}},
    {ED_SUB, {2, DEC_NUM}, {2, DEC_NUM}, {0, ED_Z}},       {ED_ADD, {2, DEC_DEN}, {0, ED_Z}, {2, DEC_DEN}},
    {ED_MUL, {2, DEC_DEN2}, {2, DEC_DEN}, {2, DEC_DEN}},   {ED_MUL, {2, DEC_DEN4}, {2, DEC_DEN2}, {2, DEC_DEN2}},
    {ED_MUL, {2, DEC_DEN6}, {2, DEC_DEN4}, {2, DEC_DEN2}}, {ED_MUL, {2, DEC_T}, {2, DEC_DEN6}, {2, DEC_NUM}},
    {ED_MUL, {2, DEC_T}, {2, DEC_T}, {2, DEC_DEN}},        {ED_POW2523, {2, DEC_T}, {2, DEC_T}, {2, DEC_EQ}},
    {ED_MUL, {2, DEC_T}, {2, DEC_T}, {2, DEC_NUM}},        {ED_MUL, {2, DEC_T}, {2, DEC_T}, {2, DEC_DEN}},
    {ED_MUL, {2, DEC_T}, {2, DEC_T}, {2, DEC_DEN}},        {ED_MUL, {0, ED_X}, {2, DEC_T}, {2, DEC_DEN}},
    {ED_MUL, {2, DEC_CHK}, {0, ED_X}, {0, ED_X}},          {ED_MUL, {2, DEC_CHK}, {2, DEC_CHK}, {2, DEC_DEN}}};
  const EdIndex *x = arg;
  Slot px = ed_at(0, ED_X);
  Slot chk = ed_at(2, DEC_CHK);
  Slot num = ed_at(2, DEC_NUM);
  Slot eq = ed_at(2, DEC_EQ);
  Slot canon = ed_at(2, DEC_CANON);
  Slot zero = ed_at(2, DEC_ZERO);
  unsigned i;
  unsigned w;
  int ok = i64_locals(s, 2) && load_at(s, 1, 3) && i64_const(s, 63) && put_byte(s, OP_I64_SHR_U) &&
           op2(s, OP_LOCAL_SET, DEC_SIGN);
  for (i = 0; i < 16 && ok; i++)
    ok = base_of(s, 0) && load_at(s, 1, i / 4u) && i64_const(s, 16u * (i % 4u)) && put_byte(s, OP_I64_SHR_U) &&
         i64_const(s, i == 15 ? 0x7FFFu : 0xFFFFu) && put_byte(s, OP_I64_AND) && memarg(s, OP_I64_STORE, ED_Y / 8 + i);
  ok = ok && call3(s, x->ed + ED_PACK, canon, ed_at(0, ED_Y), eq);
  for (w = 0; w < 4 && ok; w++)
    ok = load_at(s, 2, DEC_CANON / 8 + w) && load_at(s, 1, w) &&
         (w < 3 || (i64_const(s, 0x7FFFFFFFFFFFFFFFu) && put_byte(s, OP_I64_AND))) && put_byte(s, OP_I64_XOR) &&
         (w == 0 || put_byte(s, OP_I64_OR));
  ok = ok && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_I64_EXTEND_I32_U) && op2(s, OP_LOCAL_SET, DEC_OK) &&
       ed_store_small(s, ed_at(0, ED_Z), 1) && ed_store_const(s, ed_at(2, DEC_D), ED25519_CONST_D) &&
       ed_store_const(s, ed_at(2, DEC_SQRT_M1), ED25519_CONST_SQRT_M1) && ed_store_small(s, zero, 0) &&
       ed_steps(s, x, roots, 16) && call3(s, x->ed + ED_EQUAL, chk, num, eq) && put_byte(s, OP_I64_EQZ) &&
       ed_open(s, OP_IF) && call3(s, x->ed + ED_MUL, px, px, ed_at(2, DEC_SQRT_M1)) && put_byte(s, OP_END) &&
       ed_steps(s, x, roots + 14, 2) && op2(s, OP_LOCAL_GET, DEC_OK) && call3(s, x->ed + ED_EQUAL, chk, num, eq) &&
       put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_GET, DEC_SIGN) && call3(s, x->ed + ED_EQUAL, px, zero, eq) &&
       put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_I64_EXTEND_I32_U) &&
       put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, DEC_OK) && call3(s, x->ed + ED_PACK, canon, px, eq) &&
       load_at(s, 2, DEC_CANON / 8) && i64_const(s, 1) && put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_GET, DEC_SIGN) &&
       put_byte(s, OP_I64_NE) && ed_open(s, OP_IF) && call3(s, x->ed + ED_SUB, px, zero, px) && put_byte(s, OP_END) &&
       call3(s, x->ed + ED_MUL, ed_at(0, ED_T), px, ed_at(0, ED_Y));
  return ok && op2(s, OP_LOCAL_GET, DEC_OK) && put_byte(s, OP_END);
}

/* modl (out, x): OUT := the 64 bytes at X mod L (reduce_limbs: the byte
   limbs 63 .. 32 folded down with 16 L, then the top nibble of limb 31,
   then the byte carries; the shifts are signed). The 32 bytes go out in 4
   words. Locals: the parameters, the 64 limbs X, the carry. */
enum { MODL_X = 2, MODL_CARRY = MODL_X + 64 };

static int part_ed_modl(Sink *s, const void *arg) {
  unsigned i;
  unsigned j;
  unsigned w;
  int ok = i64_locals(s, 65);
  (void)arg;
  for (i = 0; i < 64 && ok; i++)
    ok = load_at(s, 1, i / 8u) && i64_const(s, 8u * (i % 8u)) && put_byte(s, OP_I64_SHR_U) && i64_const(s, 255) &&
         put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, MODL_X + i);
  for (i = 63; i >= 32 && ok; i--) {
    ok = i64_const(s, 0) && op2(s, OP_LOCAL_SET, MODL_CARRY);
    for (j = i - 32u; j < i - 12u && ok; j++)
      ok = op2(s, OP_LOCAL_GET, MODL_X + j) && op2(s, OP_LOCAL_GET, MODL_CARRY) && put_byte(s, OP_I64_ADD) &&
           ed_get_op(s, MODL_X + i, 16u * ed25519_order_byte(j - (i - 32u)), OP_I64_MUL) && put_byte(s, OP_I64_SUB) &&
           op2(s, OP_LOCAL_TEE, MODL_X + j) && i64_const(s, 128) && put_byte(s, OP_I64_ADD) && i64_const(s, 8) &&
           put_byte(s, OP_I64_SHR_S) && op2(s, OP_LOCAL_SET, MODL_CARRY) && op2(s, OP_LOCAL_GET, MODL_X + j) &&
           ed_get_op(s, MODL_CARRY, 8, OP_I64_SHL) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, MODL_X + j);
    ok = ok && op2(s, OP_LOCAL_GET, MODL_X + i - 12u) && op2(s, OP_LOCAL_GET, MODL_CARRY) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, MODL_X + i - 12u) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, MODL_X + i);
  }
  ok = ok && i64_const(s, 0) && op2(s, OP_LOCAL_SET, MODL_CARRY);
  for (j = 0; j < 32 && ok; j++)
    ok = op2(s, OP_LOCAL_GET, MODL_X + j) && op2(s, OP_LOCAL_GET, MODL_CARRY) && put_byte(s, OP_I64_ADD) &&
         ed_get_op(s, MODL_X + 31, 4, OP_I64_SHR_S) && i64_const(s, ed25519_order_byte(j)) && put_byte(s, OP_I64_MUL) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, MODL_X + j) && i64_const(s, 8) && put_byte(s, OP_I64_SHR_S) &&
         op2(s, OP_LOCAL_SET, MODL_CARRY) && ed_get_op(s, MODL_X + j, 255, OP_I64_AND) &&
         op2(s, OP_LOCAL_SET, MODL_X + j);
  for (j = 0; j < 32 && ok; j++)
    ok = op2(s, OP_LOCAL_GET, MODL_X + j) && ed_get_op(s, MODL_CARRY, ed25519_order_byte(j), OP_I64_MUL) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, MODL_X + j);
  for (i = 0; i < 31 && ok; i++)
    ok = op2(s, OP_LOCAL_GET, MODL_X + i + 1u) && ed_get_op(s, MODL_X + i, 8, OP_I64_SHR_S) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, MODL_X + i + 1u);
  for (w = 0; w < 4 && ok; w++) {
    ok = base_of(s, 0);
    for (j = 0; j < 8 && ok; j++)
      ok = ed_get_op(s, MODL_X + 8u * w + j, 255, OP_I64_AND) &&
           (j == 0 || (i64_const(s, 8u * j) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_OR)));
    ok = ok && memarg(s, OP_I64_STORE, w);
  }
  return ok && put_byte(s, OP_END);
}

/* verify (vk, msg, n, sig, scratch) -> bit: the bit of ed25519_verify for
   the 64 bytes at SIG on the N bytes at MSG under the 32 bytes at VK (RFC
   8032 5.1.7): S < L, A and R decode, [8]A is not the identity, and
   [8][S]B = [8](R + [k]A) with k =
   SHA-512(R || A || M) mod L, compared as X1 Z2 = X2 Z1 and Y1 Z2 = Y2 Z1
   (no Z is 0 under the complete addition). SCRATCH: A, R, B, the 2 sides,
   k, the digest, the 4 products, the work area, the SHA-512 scratch, then
   the hash input R || A || M (64 + N bytes). Locals: the parameters, OK,
   the byte index I, a byte of S. */
enum {
  VER_A = 0,
  VER_R = 512,
  VER_B = 1024,
  VER_LHS = 1536,
  VER_RHS = 2048,
  VER_K = 2560,
  VER_DIGEST = 2592,
  VER_XL = 2656,
  VER_XR = 2784,
  VER_YL = 2912,
  VER_YR = 3040,
  VER_WORK = 3168,
  VER_SHA = 4960,
  VER_HBUF = 5216
};
enum { VER_OK = 5, VER_I, VER_BYTE };

static int part_ed_verify(Sink *s, const void *arg) {
  static const EdStep products[4] = {{ED_MUL, {4, VER_XL}, {4, VER_LHS + ED_X}, {4, VER_RHS + ED_Z}},
                                     {ED_MUL, {4, VER_XR}, {4, VER_RHS + ED_X}, {4, VER_LHS + ED_Z}},
                                     {ED_MUL, {4, VER_YL}, {4, VER_LHS + ED_Y}, {4, VER_RHS + ED_Z}},
                                     {ED_MUL, {4, VER_YR}, {4, VER_RHS + ED_Y}, {4, VER_LHS + ED_Z}}};
  const EdIndex *x = arg;
  Slot lhs = ed_at(4, VER_LHS);
  Slot rhs = ed_at(4, VER_RHS);
  Slot work = ed_at(4, VER_WORK);
  Slot zero = ed_at(4, VER_XL);
  unsigned j;
  unsigned w;
  int ok = i64_locals(s, 3) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, VER_OK);
  for (j = 0; j < 32 && ok; j++)
    ok = load_at(s, 3, 4u + j / 8u) && i64_const(s, 8u * (j % 8u)) && put_byte(s, OP_I64_SHR_U) && i64_const(s, 255) &&
         put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, VER_BYTE) && i64_const(s, 1) && i64_const(s, 0) &&
         op2(s, OP_LOCAL_GET, VER_OK) && ed_get_op(s, VER_BYTE, ed25519_order_byte(j), OP_I64_GT_U) &&
         put_byte(s, OP_SELECT) && ed_get_op(s, VER_BYTE, ed25519_order_byte(j), OP_I64_LT_U) &&
         put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, VER_OK);
  ok = ok && op2(s, OP_LOCAL_GET, VER_OK) && call3(s, x->ed + ED_DECODE, ed_at(4, VER_A), ed_at(0, 0), work) &&
       put_byte(s, OP_I64_AND) && call3(s, x->ed + ED_DECODE, ed_at(4, VER_R), ed_at(3, 0), work) &&
       put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, VER_OK);
  /* A pure small-order key makes the cofactored equation independent of the
     key and message. Reject it while retaining mixed-torsion keys. */
  ok = ok && call4(s, x->ed + ED_PADD, rhs, ed_at(4, VER_A), ed_at(4, VER_A), work);
  for (j = 0; j < 2 && ok; j++) ok = call4(s, x->ed + ED_PADD, rhs, rhs, rhs, work);
  ok = ok && ed_store_small(s, zero, 0) && op2(s, OP_LOCAL_GET, VER_OK) &&
       call3(s, x->ed + ED_EQUAL, ed_at(4, VER_RHS + ED_X), zero, work) &&
       call3(s, x->ed + ED_EQUAL, ed_at(4, VER_RHS + ED_Y), ed_at(4, VER_RHS + ED_Z), work) &&
       put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_I64_EXTEND_I32_U) &&
       put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, VER_OK);
  for (w = 0; w < 4 && ok; w++)
    ok = base_of(s, 4) && load_at(s, 3, w) && memarg(s, OP_I64_STORE, VER_HBUF / 8 + w) && base_of(s, 4) &&
         load_at(s, 0, w) && memarg(s, OP_I64_STORE, VER_HBUF / 8 + 4u + w);
  ok = ok && op2(s, OP_LOCAL_GET, 2) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && ed_open(s, OP_IF) &&
       i64_const(s, 0) && op2(s, OP_LOCAL_SET, VER_I) && ed_open(s, OP_LOOP) &&
       slot_addr(s, ed_at(4, VER_HBUF + 64)) && op2(s, OP_LOCAL_GET, VER_I) && put_byte(s, OP_I64_ADD) &&
       put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, VER_I) &&
       put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64) && memarg8(s, OP_I64_LOAD8_U) &&
       memarg8(s, OP_I64_STORE8) && ed_get_op(s, VER_I, 1, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, VER_I) &&
       op2(s, OP_LOCAL_GET, 2) && put_byte(s, OP_I64_LT_U) && op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) &&
       put_byte(s, OP_END) && slot_addr(s, ed_at(4, VER_HBUF)) && ed_get_op(s, 2, 64, OP_I64_ADD) &&
       slot_addr(s, ed_at(4, VER_DIGEST)) && slot_addr(s, ed_at(4, VER_SHA)) && op2(s, OP_CALL, x->sha512) &&
       slot_addr(s, ed_at(4, VER_K)) && slot_addr(s, ed_at(4, VER_DIGEST)) && op2(s, OP_CALL, x->ed + ED_MODL) &&
       ed_store_const(s, ed_at(4, VER_B + ED_X), ED25519_CONST_BASE_X) &&
       ed_store_const(s, ed_at(4, VER_B + ED_Y), ED25519_CONST_BASE_Y) && ed_store_small(s, ed_at(4, VER_B + ED_Z), 1) &&
       call3(s, x->ed + ED_MUL, ed_at(4, VER_B + ED_T), ed_at(4, VER_B + ED_X), ed_at(4, VER_B + ED_Y)) &&
       call4(s, x->ed + ED_PMUL, lhs, ed_at(4, VER_B), ed_at(3, 32), work) &&
       call4(s, x->ed + ED_PMUL, rhs, ed_at(4, VER_A), ed_at(4, VER_K), work) &&
       call4(s, x->ed + ED_PADD, rhs, ed_at(4, VER_R), rhs, work);
  for (j = 0; j < 3 && ok; j++)
    ok = call4(s, x->ed + ED_PADD, lhs, lhs, lhs, work) && call4(s, x->ed + ED_PADD, rhs, rhs, rhs, work);
  ok = ok && ed_steps(s, x, products, 4) && op2(s, OP_LOCAL_GET, VER_OK) &&
       call3(s, x->ed + ED_EQUAL, ed_at(4, VER_XL), ed_at(4, VER_XR), work) && put_byte(s, OP_I64_AND) &&
       call3(s, x->ed + ED_EQUAL, ed_at(4, VER_YL), ed_at(4, VER_YR), work) && put_byte(s, OP_I64_AND);
  return ok && put_byte(s, OP_END);
}

/* frostVerify (IR_KERNEL_FROST): scratch := alloc (8n + VER_HBUF + 64) for
   the n = fields[0] message words; local := verify (vk = fields[1], msg =
   expr, 8n bytes, sig = fields[2], scratch), the bit 0 or 1. The scratch
   address waits in T + 2. */
static int emit_frost(Sink *s, const IrStmt *st, uint32_t t, uint32_t kernel, unsigned depth) {
  return emit_expr(s, st->fields[0], t, depth + 1u) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
         i64_const(s, VER_HBUF + 64u) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64) &&
         op2(s, OP_CALL, 0) && op2(s, OP_LOCAL_SET, t + 2u) && emit_expr(s, st->fields[1], t, depth + 1u) &&
         emit_expr(s, st->expr, t, depth + 1u) && emit_expr(s, st->fields[0], t, depth + 1u) && i64_const(s, 3) &&
         put_byte(s, OP_I64_SHL) && emit_expr(s, st->fields[2], t, depth + 1u) && op2(s, OP_LOCAL_GET, t + 2u) &&
         op2(s, OP_CALL, kernel + KERNEL_ED + ED_VERIFY) && op2(s, OP_LOCAL_SET, st->local);
}

/* The Ed25519 kernel in the kernel test module (ed25519 is the entry after
   it). */
enum { KERNEL_TEST_ED = KERNEL_TEST_SHA512 + 2 };

/* ed25519: [n, vk (4 words), sig (8 words), w_1 .. w_m] (the bytes 8 per
   word, little endian; under 13 words or n > 8m, a trap) -> the block [1,
   the verify bit] at h = 8(13 + m); the verify scratch is at h + 16. */
static int part_test_ed25519(Sink *s, const void *arg) {
  const EdIndex *x = arg;
  int ok = i64_locals(s, 1) && ed_get_op(s, 0, 13, OP_I64_LT_U) && ed_trap_if(s) && heap_local(s) &&
           i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && ed_get_op(s, 1, 104, OP_I64_SUB) &&
           put_byte(s, OP_I64_GT_U) && ed_trap_if(s) && base_of(s, 1) && i64_const(s, 1) &&
           memarg(s, OP_I64_STORE, 0) && base_of(s, 1) && i64_const(s, 8) && i64_const(s, 104) && i32_const(s, 0) &&
           memarg(s, OP_I64_LOAD, 0) && i64_const(s, 40) && slot_addr(s, ed_at(1, 16)) &&
           op2(s, OP_CALL, x->ed + ED_VERIFY) && memarg(s, OP_I64_STORE, 1);
  return ok && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* A function type: PARAMS parameters of the value type TYPE, RESULTS i64
   results. */
static int typed_func(Sink *s, unsigned params, unsigned type, unsigned results) {
  unsigned k;
  int ok = put_byte(s, TYPE_FUNC) && put_uleb(s, params);
  for (k = 0; k < params && ok; k++) ok = put_byte(s, type);
  ok = ok && put_uleb(s, results);
  for (k = 0; k < results && ok; k++) ok = put_byte(s, TYPE_I64);
  return ok;
}

static int func_type(Sink *s, unsigned params, unsigned results) {
  return typed_func(s, params, TYPE_I64, results);
}

/* The kernel test module: functions 0 .. 4 are the kernel up to hash (K =
   0; no merkle), 5 .. 7 are p2perm, p2hash and ops, 8 is the SHA-512
   kernel, 9 is sha512, 10 .. 21 are the Ed25519 kernel (EdIndex {10, 8})
   and 22 is ed25519. Types: 0 reduce, 1 mul and add (and the Ed25519 mul,
   add, sub, pow2523 and pack), 2 permute (and modl), 3 hash, 4 the
   entries, 5 the SHA-512 kernel (and padd, pmul), 6 carry, 7 equal and
   decode, 8 verify. */
static const unsigned char kernel_test_types[KERNEL_TEST_ED + ED_FUNCS + 1] = {
  0, 1, 1, 2, 3, 4, 4, 4, 5, 4, 6, 1, 1, 1, 1, 1, 7, 5, 5, 7, 2, 8, 4};
static const char *const kernel_test_names[5] = {"p2perm", "p2hash", "ops", "sha512", "ed25519"};
static const unsigned char kernel_test_entries[5] = {KERNEL_MERKLE, KERNEL_MERKLE + 1, KERNEL_MERKLE + 2,
                                                     KERNEL_TEST_SHA512 + 1, KERNEL_TEST_ED + ED_FUNCS};

static int part_kernel_test_types(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 9) && func_type(s, 10, 0) && func_type(s, 3, 0) && func_type(s, 2, 0) && func_type(s, 5, 0) &&
         func_type(s, 1, 1) && func_type(s, 4, 0) && func_type(s, 1, 0) && func_type(s, 3, 1) && func_type(s, 5, 1);
}

static int part_kernel_test_functions(Sink *s, const void *arg) {
  size_t i;
  int ok = put_uleb(s, sizeof kernel_test_types);
  (void)arg;
  for (i = 0; i < sizeof kernel_test_types && ok; i++) ok = put_uleb(s, kernel_test_types[i]);
  return ok;
}

static int part_kernel_test_exports(Sink *s, const void *arg) {
  unsigned i;
  int ok = put_uleb(s, 6);
  (void)arg;
  for (i = 0; i < 5 && ok; i++) ok = put_name(s, kernel_test_names[i]) && put_byte(s, 0) && put_uleb(s, kernel_test_entries[i]);
  return ok && put_name(s, "memory") && put_byte(s, 2) && put_uleb(s, 0);
}

static int part_kernel_test_code(Sink *s, const void *arg) {
  static const Part parts[sizeof kernel_test_types] = {
    part_reduce,      part_mul,       part_add,        part_permute,      part_hash,     part_test_permute,
    part_test_hash,   part_test_ops,  part_sha512,     part_test_sha512,  part_ed_carry, part_ed_mul,
    part_ed_add,      part_ed_sub,    part_ed_pow2523, part_ed_pack,      part_ed_equal, part_ed_padd,
    part_ed_pmul,     part_ed_decode, part_ed_modl,    part_ed_verify,    part_test_ed25519};
  static const uint32_t kernel = 0;
  static const EdIndex ed = {KERNEL_TEST_ED, KERNEL_TEST_SHA512};
  size_t i;
  int ok = put_uleb(s, sizeof kernel_test_types);
  (void)arg;
  for (i = 0; i < sizeof kernel_test_types && ok; i++)
    ok = sized(s, parts[i], i < KERNEL_TEST_ED ? (const void *)&kernel : (const void *)&ed);
  return ok;
}

/* The kernel of an IR module (K = 1 + func_count): the types reduce, mul
   and add (and the Ed25519 mul, add, sub, pow2523 and pack), permute (and
   modl), hash, merkle (and the SHA-512 kernel, padd and pmul), carry, equal
   and decode, verify (from type K), then the functions: the Poseidon2
   kernel, the SHA-512 kernel at K + KERNEL_SHA512 and the Ed25519 kernel
   from K + KERNEL_ED (EdIndex {K + KERNEL_ED, K + KERNEL_SHA512}). */
static int kernel_types(Sink *s) {
  return func_type(s, 10, 0) && func_type(s, 3, 0) && func_type(s, 2, 0) && func_type(s, 5, 0) && func_type(s, 4, 0) &&
         func_type(s, 1, 0) && func_type(s, 3, 1) && func_type(s, 5, 1);
}

static int kernel_functions(Sink *s, uint32_t base) {
  static const unsigned char types[KERNEL_FUNCS] = {0, 1, 1, 2, 3, 4, 4, 5, 1, 1, 1, 1, 1, 6, 4, 4, 6, 2, 7};
  size_t i;
  int ok = 1;
  for (i = 0; i < KERNEL_FUNCS && ok; i++) ok = put_uleb(s, base + types[i]);
  return ok;
}

static int kernel_code(Sink *s, const uint32_t *kernel) {
  static const Part parts[KERNEL_FUNCS] = {
    part_reduce,   part_mul,     part_add,     part_permute,    part_hash,    part_merkle,    part_sha512,
    part_ed_carry, part_ed_mul,  part_ed_add,  part_ed_sub,     part_ed_pow2523, part_ed_pack, part_ed_equal,
    part_ed_padd,  part_ed_pmul, part_ed_decode, part_ed_modl,  part_ed_verify};
  EdIndex ed;
  size_t i;
  int ok = 1;
  ed.ed = *kernel + KERNEL_ED;
  ed.sha512 = *kernel + KERNEL_SHA512;
  for (i = 0; i < KERNEL_FUNCS && ok; i++)
    ok = sized(s, parts[i], i < KERNEL_ED ? (const void *)kernel : (const void *)&ed);
  return ok;
}

int wasm_write_kernel_test(FILE *out, FILE *err) {
  Sink s = {out, 0, err, 0, 0};
  size_t i;
  int ok = 1;
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_kernel_test_types, NULL) &&
       section(&s, SECTION_FUNCTION, part_kernel_test_functions, NULL) &&
       section(&s, SECTION_MEMORY, part_memory, NULL) && section(&s, SECTION_EXPORT, part_kernel_test_exports, NULL) &&
       section(&s, SECTION_CODE, part_kernel_test_code, NULL);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm kernel module\n", err);
  return ok;
}

/* The Ligero kernel test module (S8 U1, D168, D190): functions 0 .. 2 are
   the Fr kernel reduce, mul and add (K = 0), 3 .. 5 are sub, inv and roots,
   6 .. 10 are scale, ntt, intt, coset_ntt and coset_intt, 11 .. 14 are the
   entries frsub, frinv, frroot and frntt; 15 .. 19 are the Merkle kernels
   sha512, bcopy, leaf, node and check (S8 U2, D208), 20 .. 22 the entries
   mleaf, mnode and mcheck; 23 and 24 are the Fiat-Shamir kernels fsdig and
   fsroot, 25 the entry fsroot (D232); 26 and 27 are fscols and fsidx, 28
   the entry fscols (D245); 29 is the Fiat-Shamir kernel fsch, 30 the entry
   fsch (D251); 31 is the proof parse kernel parse, 32 the entry parse
   (D256, D257). Types: 0 reduce, 1 mul, add, sub, inv, the 4 transforms
   and bcopy, 2 the entries, 3 roots, 4 scale, sha512, leaf, node and
   fsdig, 5 check, 6 fsroot, 7 fscols, fsidx and fsch, 8 parse (S8 U3: 1
   frload and frpow, 2 vhead, veta, vprox, vquad, vlsum, verify and their entries, lwalk, 9 agree). */
enum {
  LIG_TEST_SUB = KERNEL_ADD + 1,
  LIG_TEST_INV,
  LIG_TEST_ROOTS,
  LIG_TEST_SCALE,
  LIG_TEST_NTT,
  LIG_TEST_INTT,
  LIG_TEST_COSET_NTT,
  LIG_TEST_COSET_INTT,
  LIG_TEST_FRSUB,
  LIG_TEST_FRINV,
  LIG_TEST_FRROOT,
  LIG_TEST_FRNTT,
  LIG_TEST_SHA512,
  LIG_TEST_BCOPY,
  LIG_TEST_LEAF,
  LIG_TEST_NODE,
  LIG_TEST_CHECK,
  LIG_TEST_MLEAF,
  LIG_TEST_MNODE,
  LIG_TEST_MCHECK,
  LIG_TEST_FSDIG,
  LIG_TEST_FSROOT,
  LIG_TEST_FSROOT_ENTRY,
  LIG_TEST_FSCOLS,
  LIG_TEST_FSIDX,
  LIG_TEST_FSCOLS_ENTRY,
  LIG_TEST_FSCH,
  LIG_TEST_FSCH_ENTRY,
  LIG_TEST_PARSE,
  LIG_TEST_PARSE_ENTRY,
  LIG_TEST_FRLOAD,
  LIG_TEST_VHEAD,
  LIG_TEST_VHEAD_ENTRY,
  LIG_TEST_FRPOW,
  LIG_TEST_VETA,
  LIG_TEST_AGREE,
  LIG_TEST_VPROX,
  LIG_TEST_FRPOW_ENTRY,
  LIG_TEST_VPROX_ENTRY,
  LIG_TEST_VQUAD,
  LIG_TEST_VQUAD_ENTRY,
  LIG_TEST_LWALK,
  LIG_TEST_VLSUM,
  LIG_TEST_VLSUM_ENTRY,
  LIG_TEST_VERIFY,
  LIG_TEST_VERIFY_ENTRY,
  LIG_TEST_FUNCS
};

static const unsigned char lig_test_types[LIG_TEST_FUNCS] = {0, 1, 1, 1, 1, 3, 4, 1, 1, 1, 1, 2, 2, 2, 2,
                                                             4, 1, 4, 4, 5, 2, 2, 2, 4, 6, 2, 7, 7, 2, 7, 2, 8, 2,
                                                             1, 2, 2, 1, 2, 9, 2, 2, 2, 2, 2, 2, 2, 2, 2, 2};

static int loop_head(Sink *s);

/* The NTT kernels of the Ligero module (S8 U1, D190): ntt.c one op for one
   op. The data is canonical and each factor (a root, a power of the shift,
   1 / N) is in Montgomery form: mul (a, w R) = a w is canonical, no pass
   converts an array, and the values are the values of ntt.c limb for limb.
   W is the work block of roots: entry 0 is 1 in Montgomery form, and the
   kernels use its 4 scratch elements. An address and a count are i64. */

/* local DST := local A OP the constant C. */
static int let_const(Sink *s, uint32_t dst, uint32_t a, unsigned op, uint64_t c) {
  return op2(s, OP_LOCAL_GET, a) && i64_const(s, c) && put_byte(s, op) && op2(s, OP_LOCAL_SET, dst);
}

/* local DST := local A OP local B. */
static int let_local(Sink *s, uint32_t dst, uint32_t a, unsigned op, uint32_t b) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && put_byte(s, op) && op2(s, OP_LOCAL_SET, dst);
}

/* The tail of a do-while loop: again while local A OP local B. */
static int while_local(Sink *s, uint32_t a, unsigned op, uint32_t b) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && put_byte(s, op) && op2(s, OP_BR_IF, 0) &&
         put_byte(s, OP_END);
}

/* Traps when the condition on the stack is not 0. */
static int fr_trap_if(Sink *s) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END);
}

/* Traps when local L is above 28: no root of 1 has the order 2^L. */
static int adicity_guard(Sink *s, uint32_t l) {
  return op2(s, OP_LOCAL_GET, l) && i64_const(s, FR_TWO_ADICITY) && put_byte(s, OP_I64_GT_U) && fr_trap_if(s);
}

/* local DST := the address of element INDEX (a local) of the array at local
   0. */
static int element_at(Sink *s, uint32_t dst, uint32_t index) {
  return op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, index) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, dst);
}

/* Swaps the elements at the addresses in locals P and Q: the 2 loads of a
   limb are before its 2 stores. */
static int swap_elements(Sink *s, uint32_t p, uint32_t q) {
  unsigned k;
  int ok = 1;
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, p) && load_at(s, q, k) && base_of(s, q) && load_at(s, p, k) && memarg(s, OP_I64_STORE, k) &&
         memarg(s, OP_I64_STORE, k);
  return ok;
}

/* Scratch element 2 of the work block at local L := scratch element 0 times
   R (to Montgomery form); scratch element 1 gets R^2. */
static int scratch_montgomery(Sink *s, uint32_t mul, uint32_t l) {
  return store_element(s, element(l, ROOTS_SCRATCH + 1u), fr_r_squared()) &&
         call3(s, mul, element(l, ROOTS_SCRATCH + 2u), element(l, ROOTS_SCRATCH), element(l, ROOTS_SCRATCH + 1u));
}

/* The locals of ntt after a (0), log (1) and W (2): the count N and the end
   address of the array, the indices i and j and the bit b of reverse_bits,
   the addresses p and q of 2 elements, the stage s, the byte sizes of half
   and len, the byte offset of j and the address of the step root. */
enum {
  NTT_N = 3,
  NTT_END,
  NTT_I,
  NTT_J,
  NTT_B,
  NTT_P,
  NTT_Q,
  NTT_S,
  NTT_HALF,
  NTT_LEN,
  NTT_JB,
  NTT_STEP,
  NTT_LOCALS
};

/* reverse_bits of ntt.c on the N elements at local 0; log is 1 or more. */
static int ntt_reverse_bits(Sink *s) {
  return loop_head(s) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, NTT_J) && i64_const(s, 0) &&
         op2(s, OP_LOCAL_SET, NTT_B) && loop_head(s) && op2(s, OP_LOCAL_GET, NTT_J) &&
         op2(s, OP_LOCAL_GET, NTT_I) && op2(s, OP_LOCAL_GET, NTT_B) && put_byte(s, OP_I64_SHR_U) &&
         i64_const(s, 1) && put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 1) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_GET, NTT_B) && put_byte(s, OP_I64_SUB) &&
         put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_OR) && op2(s, OP_LOCAL_SET, NTT_J) &&
         let_const(s, NTT_B, NTT_B, OP_I64_ADD, 1) && while_local(s, NTT_B, OP_I64_LT_U, 1) &&
         op2(s, OP_LOCAL_GET, NTT_I) && op2(s, OP_LOCAL_GET, NTT_J) && put_byte(s, OP_I64_LT_U) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && element_at(s, NTT_P, NTT_I) &&
         element_at(s, NTT_Q, NTT_J) && swap_elements(s, NTT_P, NTT_Q) && put_byte(s, OP_END) &&
         let_const(s, NTT_I, NTT_I, OP_I64_ADD, 1) && while_local(s, NTT_I, OP_I64_LT_U, NTT_N);
}

/* ntt (a, log, W): the 2^log elements at A := their values at the powers of
   the primitive 2^log-th root (forward of ntt.c: the bit reversal, then the
   stages s = 1 .. log with the step root of entry s of W). A log above 28
   traps (zk_ntt gives 0). v is scratch element 0 and w is scratch element 1
   of W; w starts as entry 0 times entry 0 (1 in Montgomery form). u - v is
   stored before u + v: a[i] is u until its store. */
static int part_fr_ntt(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot v = element(2, ROOTS_SCRATCH), w = element(2, ROOTS_SCRATCH + 1u);
  Slot p = element(NTT_P, 0), q = element(NTT_Q, 0);
  return i64_locals(s, NTT_LOCALS - NTT_N) && adicity_guard(s, 1) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_RETURN) &&
         put_byte(s, OP_END) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_SHL) &&
         op2(s, OP_LOCAL_SET, NTT_N) && element_at(s, NTT_END, NTT_N) && ntt_reverse_bits(s) &&
         i64_const(s, 1) && op2(s, OP_LOCAL_SET, NTT_S) && loop_head(s) && i64_const(s, 32) &&
         op2(s, OP_LOCAL_GET, NTT_S) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, NTT_HALF) &&
         let_const(s, NTT_LEN, NTT_HALF, OP_I64_SHL, 1) &&
         op2(s, OP_LOCAL_GET, 2) && op2(s, OP_LOCAL_GET, NTT_S) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, NTT_STEP) &&
         call3(s, mul, w, element(2, 0), element(2, 0)) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, NTT_JB) &&
         loop_head(s) && let_local(s, NTT_P, 0, OP_I64_ADD, NTT_JB) && loop_head(s) &&
         let_local(s, NTT_Q, NTT_P, OP_I64_ADD, NTT_HALF) && call3(s, mul, v, q, w) &&
         call3(s, *kernel + LIG_TEST_SUB, q, p, v) && call3(s, *kernel + KERNEL_ADD, p, p, v) &&
         let_local(s, NTT_P, NTT_P, OP_I64_ADD, NTT_LEN) && while_local(s, NTT_P, OP_I64_LT_U, NTT_END) &&
         call3(s, mul, w, w, element(NTT_STEP, 0)) && let_const(s, NTT_JB, NTT_JB, OP_I64_ADD, 64) &&
         while_local(s, NTT_JB, OP_I64_LT_U, NTT_HALF) && let_const(s, NTT_S, NTT_S, OP_I64_ADD, 1) &&
         while_local(s, NTT_S, OP_I64_LE_U, 1) && put_byte(s, OP_END);
}

/* The local of scale after a (0), n (1), the factor (2) and W (3). */
enum { SCALE_END = 4 };

/* scale (a, n, factor, W): a[i] := a[i] f^i for i < n (scale_powers of
   ntt.c); FACTOR is the address of f in Montgomery form. The power is
   scratch element 0 of W: FACTOR is not that element. N is 1 or more. Local
   0 becomes the address of a[i]. */
static int part_fr_scale(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot power = element(3, ROOTS_SCRATCH);
  return i64_locals(s, 1) && element_at(s, SCALE_END, 1) && call3(s, mul, power, element(3, 0), element(3, 0)) &&
         loop_head(s) && call3(s, mul, element(0, 0), element(0, 0), power) &&
         call3(s, mul, power, power, element(2, 0)) && let_const(s, 0, 0, OP_I64_ADD, 64) &&
         while_local(s, 0, OP_I64_LT_U, SCALE_END) && put_byte(s, OP_END);
}

/* The locals of intt after a (0), log (1) and W (2). */
enum { INTT_N = 3, INTT_END, INTT_P, INTT_Q, INTT_LOCALS };

/* intt (a, log, W): the inverse of ntt (zk_intt of ntt.c): ntt, the swap of
   the entries i and N - i for 0 < i < N - i, then each entry times 1 / N.
   Scratch elements of W after ntt: 0 N and then the tmp of inv, 1 R^2, 2
   N R, 3 the inverse of N in Montgomery form. A log above 28 traps in ntt,
   before a change of A. */
static int part_fr_intt(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot size = element(2, ROOTS_SCRATCH), inv = element(2, ROOTS_SCRATCH + 3u);
  unsigned k;
  int ok = i64_locals(s, INTT_LOCALS - INTT_N) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 1) &&
           op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, *kernel + LIG_TEST_NTT) && i64_const(s, 1) &&
           op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, INTT_N) &&
           element_at(s, INTT_END, INTT_N) && let_const(s, INTT_P, 0, OP_I64_ADD, 64) &&
           let_const(s, INTT_Q, INTT_END, OP_I64_SUB, 64) && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) &&
           loop_head(s) && op2(s, OP_LOCAL_GET, INTT_P) && op2(s, OP_LOCAL_GET, INTT_Q) &&
           put_byte(s, OP_I64_GE_U) && op2(s, OP_BR_IF, 1) && swap_elements(s, INTT_P, INTT_Q) &&
           let_const(s, INTT_P, INTT_P, OP_I64_ADD, 64) && let_const(s, INTT_Q, INTT_Q, OP_I64_SUB, 64) &&
           op2(s, OP_BR, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, 2) && (k == 0 ? op2(s, OP_LOCAL_GET, INTT_N) : i64_const(s, 0)) &&
         memarg(s, OP_I64_STORE, size.bytes / 8u + k);
  return ok && scratch_montgomery(s, mul, 2) &&
         call3(s, *kernel + LIG_TEST_INV, inv, element(2, ROOTS_SCRATCH + 2u), size) &&
         op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_SET, INTT_P) && loop_head(s) &&
         call3(s, mul, element(INTT_P, 0), element(INTT_P, 0), inv) &&
         let_const(s, INTT_P, INTT_P, OP_I64_ADD, 64) && while_local(s, INTT_P, OP_I64_LT_U, INTT_END) &&
         put_byte(s, OP_END);
}

/* coset_ntt (a, log, W): a[i] := a[i] 5^i, then ntt (zk_coset_ntt of ntt.c):
   the values on the coset of the shift 5. Scratch element 2 of W is 5 R. A
   log above 28 traps before a change of A. */
static int part_fr_coset_ntt(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Fr shift = fr_small(FR_GENERATOR);
  return put_uleb(s, 0) && adicity_guard(s, 1) && store_element(s, element(2, ROOTS_SCRATCH), shift) &&
         scratch_montgomery(s, *kernel + KERNEL_MUL, 2) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 1) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_SHL) && slot_addr(s, element(2, ROOTS_SCRATCH + 2u)) &&
         op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, *kernel + LIG_TEST_SCALE) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, *kernel + LIG_TEST_NTT) &&
         put_byte(s, OP_END);
}

/* coset_intt (a, log, W): intt, then a[i] := a[i] 5^(-i) (zk_coset_intt of
   ntt.c). Scratch elements of W after intt: 0 the shift 5 and then the tmp
   of inv, 1 R^2, 2 5 R, 3 the inverse of 5 in Montgomery form. A log above
   28 traps in ntt, before a change of A. */
static int part_fr_coset_intt(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Fr g = fr_small(FR_GENERATOR);
  Slot tmp = element(2, ROOTS_SCRATCH), gi = element(2, ROOTS_SCRATCH + 3u);
  return put_uleb(s, 0) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, 2) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_INTT) && store_element(s, tmp, g) &&
         scratch_montgomery(s, *kernel + KERNEL_MUL, 2) &&
         call3(s, *kernel + LIG_TEST_INV, gi, element(2, ROOTS_SCRATCH + 2u), tmp) && op2(s, OP_LOCAL_GET, 0) &&
         i64_const(s, 1) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_SHL) && slot_addr(s, gi) &&
         op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, *kernel + LIG_TEST_SCALE) && put_byte(s, OP_END);
}

/* frsub: [a, b] (4 words for each, low word first) -> a at h = 8n, b at h +
   64, the difference at h + 128, the block [4, the 4 words] at h + 192.
   Input word q is limbs 2q and 2q + 1. */
static int part_lig_frsub(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot block = {1, 192};
  unsigned q;
  int ok = i64_locals(s, 2) && count_guard(s, 2u * FR_WORDS) && heap_local(s);
  for (q = 0; q < 2u * FR_WORDS && ok; q++)
    ok = i32_const(s, 0) && memarg(s, OP_I64_LOAD, q) && op2(s, OP_LOCAL_SET, 2) && store_split(s, 1, 2u * q, 2);
  ok = ok && call3(s, *kernel + LIG_TEST_SUB, element(1, 2), element(1, 0), element(1, 1)) && base_of(s, 1) &&
       i64_const(s, FR_WORDS) && memarg(s, OP_I64_STORE, 24);
  for (q = 0; q < FR_WORDS && ok; q++) ok = base_of(s, 1) && join(s, 1, 16u + 2u * q) && memarg(s, OP_I64_STORE, 25u + q);
  return ok && slot_addr(s, block) && put_byte(s, OP_END);
}

/* The block [4, the 4 words of element E] at word WORD of the heap in local
   1; pushes the address of the block. */
static int fr_block(Sink *s, unsigned e, uint32_t word) {
  Slot block = {1, 8u * word};
  unsigned q;
  int ok = base_of(s, 1) && i64_const(s, FR_WORDS) && memarg(s, OP_I64_STORE, word);
  for (q = 0; q < FR_WORDS && ok; q++)
    ok = base_of(s, 1) && join(s, 1, 8u * e + 2u * q) && memarg(s, OP_I64_STORE, word + 1u + q);
  return ok && slot_addr(s, block);
}

/* frinv: [a] -> [4, the inverse of a] (0 for a = 0). Elements of the heap at
   h = 8n: 0 a, 1 the factor (R^2, then 1), 2 a R and then the result, 3 the
   Montgomery inverse, 4 tmp; the block is at h + 320. */
static int part_lig_frinv(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  unsigned q;
  int ok = i64_locals(s, 2) && count_guard(s, FR_WORDS) && heap_local(s);
  for (q = 0; q < FR_WORDS && ok; q++)
    ok = i32_const(s, 0) && memarg(s, OP_I64_LOAD, q) && op2(s, OP_LOCAL_SET, 2) && store_split(s, 1, 2u * q, 2);
  return ok && store_element(s, element(1, 1), fr_r_squared()) &&
         call3(s, mul, element(1, 2), element(1, 0), element(1, 1)) &&
         call3(s, *kernel + LIG_TEST_INV, element(1, 3), element(1, 2), element(1, 4)) &&
         store_element(s, element(1, 1), fr_small(1)) && call3(s, mul, element(1, 2), element(1, 3), element(1, 1)) &&
         fr_block(s, 2, 40) && put_byte(s, OP_END);
}

/* frroot: [log] -> [4, the primitive 2^log-th root of 1] (canonical); a log
   above 28 traps. Elements of the heap at h = 8n: 0 the result, 1 the
   number 1, 3 and up the work block of roots; the block is at h + 128.
   Local 2 is log, then the address of entry log. */
static int part_lig_frroot(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot work = element(1, 3);
  return i64_locals(s, 2) && count_guard(s, 1) && heap_local(s) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) &&
         op2(s, OP_LOCAL_TEE, 2) && i64_const(s, FR_TWO_ADICITY) && put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && put_byte(s, OP_UNREACHABLE) && put_byte(s, OP_END) && slot_addr(s, work) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_ROOTS) && slot_addr(s, work) && op2(s, OP_LOCAL_GET, 2) &&
         i64_const(s, 6) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2) &&
         store_element(s, element(1, 1), fr_small(1)) &&
         call3(s, *kernel + KERNEL_MUL, element(1, 0), element(2, 0), element(1, 1)) && fr_block(s, 0, 16) &&
         put_byte(s, OP_END);
}

/* Grows the memory so that the address in local END is in it (the steps of
   alloc); traps when the memory cannot grow. */
static int grow_to(Sink *s, uint32_t end) {
  return op2(s, OP_LOCAL_GET, end) && op2(s, OP_MEMORY_SIZE, 0) && put_byte(s, OP_I64_EXTEND_I32_U) &&
         i64_const(s, 16) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, end) && i64_const(s, 65535) && put_byte(s, OP_I64_ADD) &&
         i64_const(s, 16) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_MEMORY_SIZE, 0) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I32_WRAP_I64) &&
         op2(s, OP_MEMORY_GROW, 0) && i32_const(s, ~(uint64_t)0) && put_byte(s, OP_I32_EQ) && fr_trap_if(s) &&
         put_byte(s, OP_END);
}

/* The locals of frntt after n (0) and the heap h = 8n (1): a word, the mode,
   the log, the address of the array and its end, the address of an element
   and the address of its 4 words. */
enum { FRNTT_V = 2, FRNTT_MODE, FRNTT_LOG, FRNTT_A, FRNTT_END, FRNTT_P, FRNTT_AT, FRNTT_LOCALS };

/* One pass of frntt over the elements of the array and their 4 words from
   byte 16: the words to the limbs (IN), else the limbs to the words. */
static int frntt_pass(Sink *s, int in) {
  unsigned q;
  int ok = op2(s, OP_LOCAL_GET, FRNTT_A) && op2(s, OP_LOCAL_SET, FRNTT_P) && i64_const(s, 16) &&
           op2(s, OP_LOCAL_SET, FRNTT_AT) && loop_head(s);
  for (q = 0; q < FR_WORDS && ok; q++) {
    if (in)
      ok = load_at(s, FRNTT_AT, q) && op2(s, OP_LOCAL_SET, FRNTT_V) && store_split(s, FRNTT_P, 2u * q, FRNTT_V);
    else
      ok = base_of(s, FRNTT_AT) && join(s, FRNTT_P, 2u * q) && memarg(s, OP_I64_STORE, q);
  }
  return ok && let_const(s, FRNTT_AT, FRNTT_AT, OP_I64_ADD, 32) && let_const(s, FRNTT_P, FRNTT_P, OP_I64_ADD, 64) &&
         while_local(s, FRNTT_P, OP_I64_LT_U, FRNTT_END);
}

/* frntt: [mode, log, the 4 words of each of the 2^log elements] -> [4 *
   2^log, the words of the result]; mode 0 ntt, 1 intt, 2 coset_ntt, 3
   coset_intt. Another mode, a log above 28 or another count traps. The work
   block of roots is at h = 8n and the array is at h + 2112: the memory
   grows for the array. The result block is at byte 8, on the input words. */
static int part_lig_frntt(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  unsigned m;
  int ok = i64_locals(s, FRNTT_LOCALS - 1u) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 2u + FR_WORDS) &&
           put_byte(s, OP_I64_LT_U) && fr_trap_if(s) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) &&
           op2(s, OP_LOCAL_SET, FRNTT_MODE) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 1) &&
           op2(s, OP_LOCAL_SET, FRNTT_LOG) && adicity_guard(s, FRNTT_LOG) && op2(s, OP_LOCAL_GET, FRNTT_MODE) &&
           i64_const(s, 3) && put_byte(s, OP_I64_GT_U) && fr_trap_if(s) && op2(s, OP_LOCAL_GET, 0) &&
           i64_const(s, FR_WORDS) && op2(s, OP_LOCAL_GET, FRNTT_LOG) && put_byte(s, OP_I64_SHL) &&
           i64_const(s, 2) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I64_NE) && fr_trap_if(s) && heap_local(s) &&
           slot_addr(s, element(1, ROOTS_SCRATCH + 4u)) && op2(s, OP_LOCAL_SET, FRNTT_A) &&
           op2(s, OP_LOCAL_GET, FRNTT_A) && i64_const(s, 64) && op2(s, OP_LOCAL_GET, FRNTT_LOG) &&
           put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, FRNTT_END) &&
           grow_to(s, FRNTT_END) && frntt_pass(s, 1) && op2(s, OP_LOCAL_GET, 1) &&
           op2(s, OP_CALL, *kernel + LIG_TEST_ROOTS);
  for (m = 0; m < 4 && ok; m++)
    ok = op2(s, OP_LOCAL_GET, FRNTT_MODE) && i64_const(s, m) && put_byte(s, OP_I64_EQ) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, FRNTT_A) && op2(s, OP_LOCAL_GET, FRNTT_LOG) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_CALL, *kernel + LIG_TEST_NTT + m) && put_byte(s, OP_END);
  return ok && i32_const(s, 0) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 2) && put_byte(s, OP_I64_SUB) &&
         memarg(s, OP_I64_STORE, 1) && frntt_pass(s, 0) && i64_const(s, 8) && put_byte(s, OP_END);
}

/* The Merkle kernels of the Ligero module (S8 U2, D208): the proof bytes,
   32 bytes for each element and for each hash (the form of zk_merkle_leaf),
   not the 8-limb Fr form. An address and a count are i64. */

/* One loop of bcopy (dst 0, src 1, len 2): while len >= WIDTH (8 or 1),
   copy WIDTH bytes and step the 3 locals. */
static int bcopy_loop(Sink *s, uint64_t width) {
  int wide = width == 8u;
  return put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 2) && i64_const(s, width) && put_byte(s, OP_I64_LT_U) && op2(s, OP_BR_IF, 1) &&
         base_of(s, 0) && base_of(s, 1) && (wide ? memarg(s, OP_I64_LOAD, 0) : memarg8(s, OP_I64_LOAD8_U)) &&
         (wide ? memarg(s, OP_I64_STORE, 0) : memarg8(s, OP_I64_STORE8)) && let_const(s, 0, 0, OP_I64_ADD, width) &&
         let_const(s, 1, 1, OP_I64_ADD, width) && let_const(s, 2, 2, OP_I64_SUB, width) && op2(s, OP_BR, 0) &&
         put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* bcopy (dst, src, len): a forward copy of LEN bytes, 8 bytes for each
   step, then the tail bytes (DST <= SRC, or no overlap). */
static int part_lig_bcopy(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 0) && bcopy_loop(s, 8) && bcopy_loop(s, 1) && put_byte(s, OP_END);
}

/* The work block of leaf and node is at local 3: the digest at byte 0 (64
   bytes), the scratch of sha512 from DIGEST_END (256 bytes), the input from
   byte 320. OUT is local 2. */
enum { DIGEST_END = 64, HASH_INPUT = 320 };

/* Pushes the i64 address of byte AT of the work block. */
static int hash_at(Sink *s, uint64_t at) {
  return op2(s, OP_LOCAL_GET, 3) && i64_const(s, at) && put_byte(s, OP_I64_ADD);
}

/* Input byte 0 := TAG (0 for a leaf, 1 for a node). */
static int hash_tag(Sink *s, uint64_t tag) {
  return hash_at(s, HASH_INPUT) && put_byte(s, OP_I32_WRAP_I64) && i64_const(s, tag) && memarg8(s, OP_I64_STORE8);
}

/* Input bytes AT .. AT + 31 := the 32 bytes at local FROM (bcopy). */
static int hash_put(Sink *s, uint32_t kernel, uint64_t at, uint32_t from) {
  return hash_at(s, HASH_INPUT + at) && op2(s, OP_LOCAL_GET, from) && i64_const(s, 32) &&
         op2(s, OP_CALL, kernel + LIG_TEST_BCOPY);
}

/* sha512 of the input (its address and its length are on the stack) to the
   digest, then the 32 bytes at OUT := the first 32 digest bytes. */
static int hash_end(Sink *s, uint32_t kernel) {
  unsigned k;
  int ok = op2(s, OP_LOCAL_GET, 3) && hash_at(s, DIGEST_END) && op2(s, OP_CALL, kernel + LIG_TEST_SHA512);
  for (k = 0; k < 4 && ok; k++) ok = base_of(s, 2) && load_at(s, 3, k) && memarg(s, OP_I64_STORE, k);
  return ok;
}

/* leaf (col, count, out, buf): OUT := the first 32 bytes of SHA-512 (0 ||
   the COUNT elements at COL, 32 bytes each), as zk_merkle_leaf. */
static int part_lig_leaf(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return put_uleb(s, 0) && hash_tag(s, 0) && hash_at(s, HASH_INPUT + 1u) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_LOCAL_GET, 1) && i64_const(s, 5) && put_byte(s, OP_I64_SHL) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && hash_at(s, HASH_INPUT) && op2(s, OP_LOCAL_GET, 1) &&
         i64_const(s, 5) && put_byte(s, OP_I64_SHL) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
         hash_end(s, *kernel) && put_byte(s, OP_END);
}

/* node (left, right, out, buf): OUT := the first 32 bytes of SHA-512 (1 ||
   LEFT || RIGHT), as zk_merkle_node; OUT can be LEFT or RIGHT. */
static int part_lig_node(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return put_uleb(s, 0) && hash_tag(s, 1) && hash_put(s, *kernel, 1, 0) && hash_put(s, *kernel, 33, 1) &&
         hash_at(s, HASH_INPUT) && i64_const(s, 65) && hash_end(s, *kernel) && put_byte(s, OP_END);
}

/* The locals of check: the 8 parameters, the address of the hashes, the
   node buffer, the level length, the entry read and the entry written, the
   sib hashes used, the node number, the address of the other hash (the index
   before in the first loop) and the address of the hash read. */
enum {
  MCK_ROOT,
  MCK_LOG,
  MCK_IDX,
  MCK_COUNT,
  MCK_LEAF,
  MCK_SIB,
  MCK_HASHES,
  MCK_WORK,
  MCK_HS,
  MCK_BUF,
  MCK_LEN,
  MCK_READ,
  MCK_WRITE,
  MCK_USED,
  MCK_NODE,
  MCK_OTHER,
  MCK_MINE,
  MCK_LOCALS
};

/* Returns 0 from check when the condition on the stack is not 0. */
static int mck_refuse_if(Sink *s) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, 0) && put_byte(s, OP_RETURN) &&
         put_byte(s, OP_END);
}

/* Pushes local A + (local I << SHIFT). */
static int mck_addr(Sink *s, uint32_t a, uint32_t i, uint64_t shift) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, i) && i64_const(s, shift) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD);
}

/* Pushes local A when the node number is odd, else local B. */
static int mck_pick(Sink *s, uint32_t a, uint32_t b) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && op2(s, OP_LOCAL_GET, MCK_NODE) && i64_const(s, 1) &&
         put_byte(s, OP_I64_AND) && put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_SELECT);
}

/* Pushes input word W times F (an entry reads its stream words at byte 0). */
static int mck_word(Sink *s, uint32_t w, uint64_t f) {
  return i32_const(s, 0) && memarg(s, OP_I64_LOAD, w) && (f == 1u || (i64_const(s, f) && put_byte(s, OP_I64_MUL)));
}

/* The first loop of check (good_idx, merkle.c 87): for each index V, 0 when
   V is not below 2^LOG or not above the index before it; cur := 2^LOG + V. */
static int mck_first(Sink *s) {
  return loop_head(s) && mck_addr(s, MCK_IDX, MCK_READ, 3) && put_byte(s, OP_I32_WRAP_I64) &&
         memarg(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_TEE, MCK_NODE) && i64_const(s, 1) &&
         op2(s, OP_LOCAL_GET, MCK_LOG) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_GE_U) && mck_refuse_if(s) &&
         op2(s, OP_LOCAL_GET, MCK_READ) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
         op2(s, OP_LOCAL_GET, MCK_OTHER) && op2(s, OP_LOCAL_GET, MCK_NODE) && put_byte(s, OP_I64_GE_U) &&
         put_byte(s, OP_I32_AND) && mck_refuse_if(s) && op2(s, OP_LOCAL_GET, MCK_NODE) &&
         op2(s, OP_LOCAL_SET, MCK_OTHER) && mck_addr(s, MCK_WORK, MCK_READ, 3) && put_byte(s, OP_I32_WRAP_I64) &&
         i64_const(s, 1) && op2(s, OP_LOCAL_GET, MCK_LOG) && put_byte(s, OP_I64_SHL) &&
         op2(s, OP_LOCAL_GET, MCK_NODE) && put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0) &&
         let_const(s, MCK_READ, MCK_READ, OP_I64_ADD, 1) && while_local(s, MCK_READ, OP_I64_LT_U, MCK_COUNT);
}

/* One step of a level (merkle.c 142 to 154): the node V := cur READ; a pair
   (V even, READ + 1 < LEN, cur READ + 1 = V + 1) takes the next hash, else
   the next sib hash (0 when all HASHES are used); hash WRITE := node (the
   two hashes in the order of V & 1), cur WRITE := V >> 1. */
static int mck_step(Sink *s, uint32_t kernel) {
  return mck_addr(s, MCK_WORK, MCK_READ, 3) && put_byte(s, OP_I32_WRAP_I64) && memarg(s, OP_I64_LOAD, 0) &&
         op2(s, OP_LOCAL_SET, MCK_NODE) && mck_addr(s, MCK_HS, MCK_READ, 5) && op2(s, OP_LOCAL_SET, MCK_MINE) &&
         op2(s, OP_LOCAL_GET, MCK_NODE) && i64_const(s, 1) && put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_EQZ) &&
         op2(s, OP_LOCAL_GET, MCK_READ) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, MCK_LEN) && put_byte(s, OP_I64_LT_U) && put_byte(s, OP_I32_AND) &&
         mck_addr(s, MCK_WORK, MCK_READ, 3) && put_byte(s, OP_I32_WRAP_I64) && memarg(s, OP_I64_LOAD, 1) &&
         op2(s, OP_LOCAL_GET, MCK_NODE) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I64_EQ) &&
         put_byte(s, OP_I32_AND) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         let_const(s, MCK_OTHER, MCK_MINE, OP_I64_ADD, 32) && let_const(s, MCK_READ, MCK_READ, OP_I64_ADD, 2) &&
         put_byte(s, OP_ELSE) && op2(s, OP_LOCAL_GET, MCK_USED) && op2(s, OP_LOCAL_GET, MCK_HASHES) &&
         put_byte(s, OP_I64_GE_U) && mck_refuse_if(s) && mck_addr(s, MCK_SIB, MCK_USED, 5) &&
         op2(s, OP_LOCAL_SET, MCK_OTHER) && let_const(s, MCK_USED, MCK_USED, OP_I64_ADD, 1) &&
         let_const(s, MCK_READ, MCK_READ, OP_I64_ADD, 1) && put_byte(s, OP_END) && mck_pick(s, MCK_OTHER, MCK_MINE) &&
         mck_pick(s, MCK_MINE, MCK_OTHER) && mck_addr(s, MCK_HS, MCK_WRITE, 5) && op2(s, OP_LOCAL_GET, MCK_BUF) &&
         op2(s, OP_CALL, kernel + LIG_TEST_NODE) && mck_addr(s, MCK_WORK, MCK_WRITE, 3) &&
         put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, MCK_NODE) && i64_const(s, 1) &&
         put_byte(s, OP_I64_SHR_U) && memarg(s, OP_I64_STORE, 0) && let_const(s, MCK_WRITE, MCK_WRITE, OP_I64_ADD, 1);
}

/* check (root, log, idx, count, leaf, sib, hashes, work) -> 1 or 0, as
   zk_merkle_check (ZK_MERKLE_LOG_MAX is 28): IDX holds COUNT i64 words; the
   work block holds cur (COUNT words), then the hashes (COUNT * 32 bytes, a
   copy of LEAF), then the node buffer (385 bytes). A level replaces cur and
   the hashes in place; LOG counts the levels down. The end test: all HASHES
   are used and hash 0 = ROOT. */
static int part_lig_check(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  unsigned k;
  int ok = i64_locals(s, MCK_LOCALS - MCK_HS) && op2(s, OP_LOCAL_GET, MCK_LOG) && i64_const(s, 28) &&
           put_byte(s, OP_I64_GT_U) && mck_refuse_if(s) && op2(s, OP_LOCAL_GET, MCK_COUNT) &&
           put_byte(s, OP_I64_EQZ) && mck_refuse_if(s) && mck_first(s) && mck_addr(s, MCK_WORK, MCK_COUNT, 3) &&
           op2(s, OP_LOCAL_SET, MCK_HS) && mck_addr(s, MCK_HS, MCK_COUNT, 5) && op2(s, OP_LOCAL_SET, MCK_BUF) &&
           op2(s, OP_LOCAL_GET, MCK_HS) && op2(s, OP_LOCAL_GET, MCK_LEAF) && op2(s, OP_LOCAL_GET, MCK_COUNT) &&
           i64_const(s, 5) && put_byte(s, OP_I64_SHL) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
           op2(s, OP_LOCAL_GET, MCK_COUNT) && op2(s, OP_LOCAL_SET, MCK_LEN) && put_byte(s, OP_BLOCK) &&
           put_byte(s, TYPE_EMPTY) && loop_head(s) && op2(s, OP_LOCAL_GET, MCK_LOG) && put_byte(s, OP_I64_EQZ) &&
           op2(s, OP_BR_IF, 1) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, MCK_READ) && i64_const(s, 0) &&
           op2(s, OP_LOCAL_SET, MCK_WRITE) && loop_head(s) && mck_step(s, *kernel) &&
           while_local(s, MCK_READ, OP_I64_LT_U, MCK_LEN) && op2(s, OP_LOCAL_GET, MCK_WRITE) &&
           op2(s, OP_LOCAL_SET, MCK_LEN) && let_const(s, MCK_LOG, MCK_LOG, OP_I64_SUB, 1) && op2(s, OP_BR, 0) &&
           put_byte(s, OP_END) && put_byte(s, OP_END) &&
           op2(s, OP_LOCAL_GET, MCK_USED) && op2(s, OP_LOCAL_GET, MCK_HASHES) && put_byte(s, OP_I64_EQ);
  for (k = 0; k < 4 && ok; k++)
    ok = load_at(s, MCK_HS, k) && load_at(s, MCK_ROOT, k) && put_byte(s, OP_I64_EQ) && put_byte(s, OP_I32_AND);
  return ok && put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_END);
}

/* mleaf: [count, the COUNT elements, 4 words for each: the 32 bytes, 8 in
   each word, low byte first] -> the block [4, the 4 words of the hash] at
   h = 8n, the work block at h + 40. A trap when n is 0 or not 4 count + 1.
   Local 2 is the end of the work block (h + 40 + 320 + 1 + 8 (n - 1)). */
static int part_lig_mleaf(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot out = {1, 8};
  Slot buf = {1, 40};
  return i64_locals(s, 2) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_EQZ) && fr_trap_if(s) &&
         i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && i64_const(s, 2) && put_byte(s, OP_I64_SHL) &&
         i64_const(s, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_NE) &&
         fr_trap_if(s) && heap_local(s) && let_const(s, 2, 1, OP_I64_SHL, 1) && let_const(s, 2, 2, OP_I64_ADD, 353) &&
         grow_to(s, 2) && i64_const(s, 8) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 0) && slot_addr(s, out) &&
         slot_addr(s, buf) && op2(s, OP_CALL, *kernel + LIG_TEST_LEAF) && base_of(s, 1) && i64_const(s, 4) &&
         memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* mnode: [left, right (4 words for each), mode] -> the block [4, the 4
   words of the hash] at h = 72, the work block at h + 40. Mode 0 writes
   the hash to h + 8; another mode writes it over LEFT (out = left), and
   the block gets a copy. Local 2 is the end of the work block, then OUT. */
static int part_lig_mnode(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot out = {1, 8};
  Slot buf = {1, 40};
  unsigned k;
  int ok = i64_locals(s, 2) && count_guard(s, 9) && heap_local(s) && let_const(s, 2, 1, OP_I64_ADD, 425) &&
           grow_to(s, 2) && slot_addr(s, out) && i64_const(s, 0) && i32_const(s, 0) && memarg(s, OP_I64_LOAD, 8) &&
           put_byte(s, OP_I64_EQZ) && put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, 2) && i64_const(s, 0) &&
           i64_const(s, 32) && op2(s, OP_LOCAL_GET, 2) && slot_addr(s, buf) &&
           op2(s, OP_CALL, *kernel + LIG_TEST_NODE) && base_of(s, 1) && i64_const(s, 4) && memarg(s, OP_I64_STORE, 0);
  for (k = 0; k < 4 && ok; k++) ok = base_of(s, 1) && load_at(s, 2, k) && memarg(s, OP_I64_STORE, 1u + k);
  return ok && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* mcheck: [log, count, hashes, root (4 words), the COUNT indexes, the COUNT
   leaf hashes and the HASHES sib hashes (4 words for each)] -> the block [1,
   the result of check] at h = 8n, the work block at h + 16. A trap when n is
   below 7 or not 7 + 5 count + 4 hashes. Local 2 is the end of the work
   block (h + 16 + 40 count + 385). */
static int part_lig_mcheck(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot work = {1, 16};
  return i64_locals(s, 2) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 7) && put_byte(s, OP_I64_LT_U) &&
         fr_trap_if(s) && mck_word(s, 1, 5) && mck_word(s, 2, 4) && put_byte(s, OP_I64_ADD) && i64_const(s, 7) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_NE) && fr_trap_if(s) &&
         heap_local(s) && mck_word(s, 1, 40) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_ADD) &&
         i64_const(s, 401) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2) && grow_to(s, 2) &&
         base_of(s, 1) && i64_const(s, 24) && mck_word(s, 0, 1) && i64_const(s, 56) && mck_word(s, 1, 1) &&
         mck_word(s, 1, 8) && i64_const(s, 56) && put_byte(s, OP_I64_ADD) && mck_word(s, 1, 40) &&
         i64_const(s, 56) && put_byte(s, OP_I64_ADD) && mck_word(s, 2, 1) && slot_addr(s, work) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_CHECK) && memarg(s, OP_I64_STORE, 1) && base_of(s, 1) &&
         i64_const(s, 1) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* The 32-bit form (D215): i64.load32_u or i64.store32, align 0, at byte
   OFFSET of the i32 address on the stack: one op for each u32. */
static int memarg32(Sink *s, unsigned op, uint32_t offset) {
  return put_byte(s, op) && put_uleb(s, 0) && put_uleb(s, offset);
}

/* COUNT (a local, it ends at 0) times: PER u32 values at local DST, low
   byte first, := the PER i64 words at local SRC, one i64.store32 each; SRC
   steps 8 PER bytes and DST 4 PER bytes. */
static int fs_words(Sink *s, uint32_t src, uint32_t dst, uint32_t count, unsigned per) {
  unsigned k;
  int ok = put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY) &&
           op2(s, OP_LOCAL_GET, count) && put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 1);
  for (k = 0; k < per && ok; k++)
    ok = base_of(s, dst) && load_at(s, src, k) && memarg32(s, OP_I64_STORE32, 4u * k);
  return ok && let_const(s, src, src, OP_I64_ADD, 8u * per) && let_const(s, dst, dst, OP_I64_ADD, 4u * per) &&
         let_const(s, count, count, OP_I64_SUB, 1) && op2(s, OP_BR, 0) && put_byte(s, OP_END) &&
         put_byte(s, OP_END);
}

/* fsdig (words, count, out, buf): OUT := SHA-512 of the COUNT u32 values in
   the i64 words at WORDS, 4 bytes each, low byte first (64 bytes: the
   circuit_digest of lig.c over the 5 header words and the code words). The
   input is at buf + HASH_INPUT; local 4 is its cursor. */
static int part_lig_fsdig(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return i64_locals(s, 1) && hash_at(s, HASH_INPUT) && op2(s, OP_LOCAL_SET, 4) && fs_words(s, 0, 4, 1, 1) &&
         hash_at(s, HASH_INPUT) && op2(s, OP_LOCAL_GET, 4) && hash_at(s, HASH_INPUT) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_GET, 2) && hash_at(s, DIGEST_END) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_SHA512) && put_byte(s, OP_END);
}

/* The constants of seed_root: TAG_ROOT of lig.c (27 bytes with its 0 byte),
   LIG_VERSION and LIG_COLUMNS of lig.h, emitted by fsroot (the fsroot row
   pins them). The byte offsets in the input: the tag, the version, the 5
   head words, the column count, the digest, the input count, the elements. */
static const char FS_TAG_ROOT[] = "charter-lang ligero 1 root";
enum { FS_VERSION = 2, FS_COLUMNS = 309 };
enum { FSR_VERSION = 27, FSR_HEAD = 31, FSR_COLS = 51, FSR_DIGEST = 55, FSR_INPUTS = 119, FSR_ELEMS = 123 };

/* Bytes 4 J .. 4 J + 3 of TAG (SIZE bytes), low byte first; 0 past its end. */
static uint64_t fs_tag_word(const char *tag, size_t size, unsigned j) {
  uint64_t v = 0;
  unsigned b;
  for (b = 0; b < 4; b++) {
    size_t at = 4u * j + b;
    uint64_t c = at < size ? (uint64_t)(unsigned char)tag[at] : 0u;
    v |= c << (8u * b);
  }
  return v;
}

/* The store32 words of TAG (SIZE bytes, its 0 byte too) from byte 0 of the
   address in local L (D243: fsroot and fscols). */
static int fs_tag(Sink *s, uint32_t l, const char *tag, size_t size) {
  unsigned j;
  int ok = 1;
  for (j = 0; 4u * j < size && ok; j++)
    ok = base_of(s, l) && i64_const(s, fs_tag_word(tag, size, j)) && memarg32(s, OP_I64_STORE32, 4u * j);
  return ok;
}

/* fsroot (digest, head, input, inputs, output, outputs, root, out, buf):
   OUT := the 64 bytes of seed_root of lig.c, SHA-512 of the input at buf +
   HASH_INPUT (local 9): the tag, the version, the 5 head words at HEAD
   (log_k, l, n, vrows, trows), 309, the 64 bytes at DIGEST, INPUTS, the
   INPUTS elements at INPUT (8 limb words each, 32 bytes in the input),
   OUTPUTS, the OUTPUTS elements at OUTPUT, the 32 bytes at ROOT. The tag
   words go first: the version store gives byte 27. Local 10 is the cursor
   from the elements. */
enum { FSR_P = 9, FSR_AT };

static int part_lig_fsroot(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot input = {8, HASH_INPUT};
  Slot scratch = {8, DIGEST_END};
  Slot digest_at = {FSR_P, FSR_DIGEST};
  Slot elems_at = {FSR_P, FSR_ELEMS};
  unsigned j;
  int ok = i64_locals(s, 2) && slot_addr(s, input) && op2(s, OP_LOCAL_SET, FSR_P) &&
           fs_tag(s, FSR_P, FS_TAG_ROOT, sizeof FS_TAG_ROOT);
  for (j = 0; j < 5 && ok; j++)
    ok = base_of(s, FSR_P) && load_at(s, 1, j) && memarg32(s, OP_I64_STORE32, FSR_HEAD + 4u * j);
  return ok && base_of(s, FSR_P) && i64_const(s, FS_VERSION) && memarg32(s, OP_I64_STORE32, FSR_VERSION) &&
         base_of(s, FSR_P) && i64_const(s, FS_COLUMNS) && memarg32(s, OP_I64_STORE32, FSR_COLS) &&
         slot_addr(s, digest_at) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 64) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && base_of(s, FSR_P) && op2(s, OP_LOCAL_GET, 3) &&
         memarg32(s, OP_I64_STORE32, FSR_INPUTS) && slot_addr(s, elems_at) && op2(s, OP_LOCAL_SET, FSR_AT) &&
         fs_words(s, 2, FSR_AT, 3, 8) && base_of(s, FSR_AT) && op2(s, OP_LOCAL_GET, 5) &&
         memarg32(s, OP_I64_STORE32, 0) && let_const(s, FSR_AT, FSR_AT, OP_I64_ADD, 4) &&
         fs_words(s, 4, FSR_AT, 5, 8) && op2(s, OP_LOCAL_GET, FSR_AT) && op2(s, OP_LOCAL_GET, 6) &&
         i64_const(s, 32) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && slot_addr(s, input) &&
         op2(s, OP_LOCAL_GET, FSR_AT) && i64_const(s, 32) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, FSR_P) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_GET, 7) &&
         slot_addr(s, scratch) && op2(s, OP_CALL, *kernel + LIG_TEST_SHA512) && put_byte(s, OP_END);
}

/* fsroot (the entry, D208: fsdig, then fsroot): [cw, inputs, outputs, root
   (4 words), head (5 words), the CW circuit words (the 5 header words, then
   the code words), the INPUTS and the OUTPUTS elements (8 limb words for
   each)] -> the block [16, the 64 bytes of fsdig, the 64 bytes of fsroot]
   at h = 8n, the work block at h + 136. A trap when n is below 12 or not 12
   + cw + 8 inputs + 8 outputs. Local 2 is the end of the work block (h +
   136 + 479 + 4 cw + 32 inputs + 32 outputs). */
static int part_lig_fsroot_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot dig_at = {1, 8};
  Slot out_at = {1, 72};
  Slot buf = {1, 136};
  return i64_locals(s, 2) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 12) && put_byte(s, OP_I64_LT_U) &&
         fr_trap_if(s) && mck_word(s, 0, 1) && mck_word(s, 1, 8) && put_byte(s, OP_I64_ADD) &&
         mck_word(s, 2, 8) && put_byte(s, OP_I64_ADD) && i64_const(s, 12) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_NE) && fr_trap_if(s) && heap_local(s) &&
         mck_word(s, 0, 4) && mck_word(s, 1, 32) && put_byte(s, OP_I64_ADD) && mck_word(s, 2, 32) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_ADD) && i64_const(s, 615) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2) && grow_to(s, 2) && i64_const(s, 96) &&
         mck_word(s, 0, 1) && slot_addr(s, dig_at) && slot_addr(s, buf) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSDIG) && slot_addr(s, dig_at) && i64_const(s, 56) &&
         mck_word(s, 0, 8) && i64_const(s, 96) && put_byte(s, OP_I64_ADD) && mck_word(s, 1, 1) &&
         mck_word(s, 0, 8) && mck_word(s, 1, 64) && put_byte(s, OP_I64_ADD) && i64_const(s, 96) &&
         put_byte(s, OP_I64_ADD) && mck_word(s, 2, 1) && i64_const(s, 24) && slot_addr(s, out_at) &&
         slot_addr(s, buf) && op2(s, OP_CALL, *kernel + LIG_TEST_FSROOT) && base_of(s, 1) &&
         i64_const(s, 16) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* fscols (rootseed, q, qbytes, out, buf), D243: OUT := the 64 bytes of
   seed_cols of lig.c, SHA-512 of the input at buf + HASH_INPUT (local 5):
   the tag FS_TAG_COLS (30 bytes with its 0 byte), the 64 bytes at
   ROOTSEED, the QBYTES bytes at Q. The tag words go first: the seed copy
   gives bytes 30 and 31. */
static const char FS_TAG_COLS[] = "charter-lang ligero 1 columns";
enum { FSC_SEED = 30, FSC_Q = FSC_SEED + 64, FSC_P = 5 };

static int part_lig_fscols(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot input = {4, HASH_INPUT};
  Slot scratch = {4, DIGEST_END};
  Slot seed_at = {FSC_P, FSC_SEED};
  Slot q_at = {FSC_P, FSC_Q};
  return i64_locals(s, 1) && slot_addr(s, input) && op2(s, OP_LOCAL_SET, FSC_P) &&
         fs_tag(s, FSC_P, FS_TAG_COLS, sizeof FS_TAG_COLS) && slot_addr(s, seed_at) && op2(s, OP_LOCAL_GET, 0) &&
         i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && slot_addr(s, q_at) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, 2) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         op2(s, OP_LOCAL_GET, FSC_P) && op2(s, OP_LOCAL_GET, 2) && i64_const(s, FSC_Q) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, 3) && slot_addr(s, scratch) && op2(s, OP_CALL, *kernel + LIG_TEST_SHA512) &&
         put_byte(s, OP_END);
}

/* The locals of fsidx (D244): P = buf + HASH_INPUT, the stream counter, the
   count of new columns, the byte offset in the digest, the column. */
enum { FSI_P = 5, FSI_AT, FSI_COUNT, FSI_I, FSI_J };

/* block, loop (fsi_close ends them). */
static int fsi_open(Sink *s) {
  return put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY);
}

/* br 0, then the 2 ends of fsi_open. */
static int fsi_close(Sink *s) {
  return op2(s, OP_BR, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* Pushes the i32 address local A + local B. */
static int fsi_at(Sink *s, uint32_t a, uint32_t b) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64);
}

/* The idx pass of fsidx (step 4 of D244): count := 0; for each j below n
   with seen[j] = 1, word COUNT of idx := j and count += 1. */
static int fsi_idx(Sink *s) {
  return i64_const(s, 0) && op2(s, OP_LOCAL_SET, FSI_COUNT) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, FSI_J) &&
         fsi_open(s) && op2(s, OP_LOCAL_GET, FSI_J) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_GE_U) &&
         op2(s, OP_BR_IF, 1) && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && fsi_at(s, 3, FSI_J) &&
         memarg8(s, OP_I64_LOAD8_U) && put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 0) && op2(s, OP_LOCAL_GET, 2) &&
         op2(s, OP_LOCAL_GET, FSI_COUNT) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) &&
         put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, FSI_J) && memarg32(s, OP_I64_STORE, 0) &&
         let_const(s, FSI_COUNT, FSI_COUNT, OP_I64_ADD, 1) && put_byte(s, OP_END) &&
         let_const(s, FSI_J, FSI_J, OP_I64_ADD, 1) && fsi_close(s);
}

/* fsidx (seed, n, idx, seen, buf), D244: the 309 columns of lig_columns
   for the 64 bytes at SEED and N columns (a power of 2, a multiple of 8),
   in increasing order, as i64 words at IDX. SEEN gets N bytes (0 or 1).
   The stream (D205): SHA-512 of the seed, the byte 3 and the counter (8
   bytes, low first) at P, the digest at buf; its 16 u32 values AND (n - 1)
   are the draws. */
static int part_lig_fsidx(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot input = {4, HASH_INPUT};
  Slot scratch = {4, DIGEST_END};
  return i64_locals(s, 5) && slot_addr(s, input) && op2(s, OP_LOCAL_SET, FSI_P) && fsi_open(s) &&
         op2(s, OP_LOCAL_GET, FSI_J) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_GE_U) && op2(s, OP_BR_IF, 1) &&
         fsi_at(s, 3, FSI_J) && i64_const(s, 0) && memarg32(s, OP_I64_STORE, 0) &&
         let_const(s, FSI_J, FSI_J, OP_I64_ADD, 8) && fsi_close(s) && op2(s, OP_LOCAL_GET, FSI_P) &&
         op2(s, OP_LOCAL_GET, 0) && i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         base_of(s, FSI_P) && i64_const(s, 3) && memarg32(s, OP_I64_STORE8, 64) && fsi_open(s) &&
         op2(s, OP_LOCAL_GET, FSI_COUNT) && i64_const(s, FS_COLUMNS) && put_byte(s, OP_I64_GE_U) &&
         op2(s, OP_BR_IF, 1) && base_of(s, FSI_P) && op2(s, OP_LOCAL_GET, FSI_AT) && memarg32(s, OP_I64_STORE, 65) &&
         op2(s, OP_LOCAL_GET, FSI_P) && i64_const(s, 73) && op2(s, OP_LOCAL_GET, 4) && slot_addr(s, scratch) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_SHA512) && let_const(s, FSI_AT, FSI_AT, OP_I64_ADD, 1) &&
         i64_const(s, 0) && op2(s, OP_LOCAL_SET, FSI_I) && fsi_open(s) && op2(s, OP_LOCAL_GET, FSI_I) &&
         i64_const(s, 64) && put_byte(s, OP_I64_GE_U) && op2(s, OP_BR_IF, 1) && op2(s, OP_LOCAL_GET, FSI_COUNT) &&
         i64_const(s, FS_COLUMNS) && put_byte(s, OP_I64_GE_U) && op2(s, OP_BR_IF, 1) && fsi_at(s, 4, FSI_I) &&
         memarg32(s, OP_I64_LOAD32_U, 0) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 1) && put_byte(s, OP_I64_SUB) &&
         put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, FSI_J) && op2(s, OP_LOCAL_GET, FSI_COUNT) &&
         i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
         fsi_at(s, 3, FSI_J) && memarg8(s, OP_I64_LOAD8_U) && put_byte(s, OP_I64_SUB) &&
         op2(s, OP_LOCAL_SET, FSI_COUNT) && fsi_at(s, 3, FSI_J) && i64_const(s, 1) && memarg8(s, OP_I64_STORE8) &&
         let_const(s, FSI_I, FSI_I, OP_I64_ADD, 4) && fsi_close(s) && fsi_close(s) && fsi_idx(s) &&
         put_byte(s, OP_END);
}

/* fscols (the entry, D245: fscols, then fsidx): [n, qw, the 8 root seed
   words, the qw q words] -> the block [317, seed2 (8 words), the 309 idx
   words] at h = 8 nwords; buf = h + 2544, seen (local 2) = buf + 414 + 8
   qw, end (local 3) = seen + n. A trap when nwords is below 10 or not 10 +
   qw, when n is outside 2^11 .. 2^28 or not a power of 2. */
static int part_lig_fscols_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot seed2_at = {1, 8};
  Slot idx_at = {1, 72};
  Slot buf = {1, 2544};
  return i64_locals(s, 3) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 10) && put_byte(s, OP_I64_LT_U) &&
         fr_trap_if(s) && mck_word(s, 1, 1) && i64_const(s, 10) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_NE) && fr_trap_if(s) && mck_word(s, 0, 1) &&
         i64_const(s, 2048) && put_byte(s, OP_I64_SUB) && i64_const(s, (1u << 28) - 2048u) &&
         put_byte(s, OP_I64_GT_U) && fr_trap_if(s) && mck_word(s, 0, 1) && mck_word(s, 0, 1) && i64_const(s, 1) &&
         put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_AND) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
         fr_trap_if(s) && heap_local(s) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 2958) &&
         put_byte(s, OP_I64_ADD) && mck_word(s, 1, 8) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2) &&
         op2(s, OP_LOCAL_GET, 2) && mck_word(s, 0, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 3) &&
         grow_to(s, 3) && i64_const(s, 16) && i64_const(s, 80) && mck_word(s, 1, 8) && slot_addr(s, seed2_at) &&
         slot_addr(s, buf) && op2(s, OP_CALL, *kernel + LIG_TEST_FSCOLS) && slot_addr(s, seed2_at) &&
         mck_word(s, 0, 1) && slot_addr(s, idx_at) && op2(s, OP_LOCAL_GET, 2) && slot_addr(s, buf) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSIDX) && base_of(s, 1) && i64_const(s, 317) &&
         memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* fch_factor = 2^128 2^256 mod r: the factor 2^128 in the Montgomery form
   of mul (data canonical, factors Montgomery, D166 D167). The constant is
   emitted, as FS_TAG_ROOT is (D233), so that wasm.c needs no fr.c (D252);
   the fsch row pins it. */
static const uint32_t fch_factor[8] = {0xef8cfeb9u, 0xb075da81u, 0xa5b6cd8cu, 0xa7f12accu,
                                       0x7957bf7bu, 0x32c47504u, 0x48ffa25eu, 0x03d581d7u};

/* fsch (D208, D251): out = lig_challenge(seed, dom, at). The stream input
   at buf + 320: seed (64 bytes), dom (1 byte), at (8 bytes, low first);
   SHA-512 to buf. Then out = part 3 and out = out 2^128 + part p for p =
   2, 1, 0 (part p = the 4 u32 of the digest bytes 16 p .. 16 p + 15, low
   first, below 2^128 < r): 3 mul by fch_factor and 3 add, OUT = A of both
   (mul and add read A and B first). buf: FCH_BYTES bytes; after the hash,
   the factor at word FCH_WF of buf and the part at word FCH_WPART. */
enum { FCH_WF = 40, FCH_WPART = 48, FCH_BYTES = 448 };

/* Element words W .. W + 7 at base local L: the 4 u32 of digest part P
   (the digest at buf, local 4), then 4 zero words. */
static int fch_part(Sink *s, uint32_t l, uint32_t w, unsigned p) {
  unsigned j;
  int ok = 1;
  for (j = 0; j < 8 && ok; j++)
    ok = base_of(s, l) &&
         (j < 4 ? base_of(s, 4) && memarg32(s, OP_I64_LOAD32_U, 16u * p + 4u * j) : i64_const(s, 0)) &&
         memarg(s, OP_I64_STORE, w + j);
  return ok;
}

static int part_lig_fsch(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot input = {4, HASH_INPUT};
  Slot scratch = {4, DIGEST_END};
  Slot factor = {4, 8 * FCH_WF};
  Slot part = {4, 8 * FCH_WPART};
  unsigned j, p;
  int ok = i64_locals(s, 1) && slot_addr(s, input) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 64) &&
           op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && base_of(s, 4) && op2(s, OP_LOCAL_GET, 1) &&
           memarg32(s, OP_I64_STORE8, HASH_INPUT + 64) && base_of(s, 4) && op2(s, OP_LOCAL_GET, 2) &&
           memarg32(s, OP_I64_STORE, HASH_INPUT + 65) && slot_addr(s, input) && i64_const(s, 73) &&
           op2(s, OP_LOCAL_GET, 4) && slot_addr(s, scratch) && op2(s, OP_CALL, *kernel + LIG_TEST_SHA512) &&
           fch_part(s, 3, 0, 3);
  for (j = 0; j < 8 && ok; j++)
    ok = base_of(s, 4) && i64_const(s, fch_factor[j]) && memarg(s, OP_I64_STORE, FCH_WF + j);
  for (p = 3; p-- > 0 && ok;)
    ok = fch_part(s, 4, FCH_WPART, p) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_LOCAL_GET, 3) &&
         slot_addr(s, factor) && op2(s, OP_CALL, *kernel + KERNEL_MUL) && op2(s, OP_LOCAL_GET, 3) &&
         op2(s, OP_LOCAL_GET, 3) && slot_addr(s, part) && op2(s, OP_CALL, *kernel + KERNEL_ADD);
  return ok && put_byte(s, OP_END);
}

/* fsch (the entry, D251): [the 8 seed words, dom, at] -> the block [8,
   the 8 limb words of lig_challenge(seed, dom, at)] at h = 8 nwords; buf
   = h + 72, end (local 2) = buf + FCH_BYTES. A trap when nwords is not
   10. */
static int part_lig_fsch_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot out_at = {1, 8};
  Slot buf = {1, 72};
  return i64_locals(s, 2) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 10) && put_byte(s, OP_I64_NE) &&
         fr_trap_if(s) && heap_local(s) && op2(s, OP_LOCAL_GET, 1) && i64_const(s, 72 + FCH_BYTES) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2) && grow_to(s, 2) && i64_const(s, 0) &&
         mck_word(s, 8, 1) && mck_word(s, 9, 1) && slot_addr(s, out_at) && slot_addr(s, buf) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSCH) && base_of(s, 1) && i64_const(s, 8) && memarg(s, OP_I64_STORE, 0) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* The proof parse of the Ligero module (S8 U2 step 3, D256): the checks of
   verify_run (lig.c 870 to 890) in that order. prs_mod = r, 4 words, low word
   first (the apply script computes them from r). */
static const uint64_t prs_mod[4] = {0x43e1f593f0000001u, 0x2833e84879b97091u, 0xb85045b68181585du,
                                    0x30644e72e131a029u};

enum {
  PRS_PROOF,
  PRS_COUNT,
  PRS_LOG,
  PRS_ROWS,
  PRS_OUT,
  PRS_COL,
  PRS_CNT,
  PRS_SIB,
  PRS_HASH,
  PRS_AT,
  PRS_END,
  PRS_LOCALS
};

/* When the condition on the stack is not 0, the kernel returns 7
   (LIG_ERR_FORMAT). */
static int prs_refuse_if(Sink *s) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, 7) && put_byte(s, OP_RETURN) &&
         put_byte(s, OP_END);
}

/* The u32 of the proof at byte OFF (low byte first), as an i64. */
static int prs_u32(Sink *s, uint32_t off) {
  return base_of(s, PRS_PROOF) && memarg32(s, OP_I64_LOAD32_U, off);
}

/* Word J of the element at local PRS_AT, OP word J of r: an i32. */
static int prs_word(Sink *s, uint32_t j, unsigned op) {
  return base_of(s, PRS_AT) && memarg(s, OP_I64_LOAD, j) && i64_const(s, prs_mod[j]) && put_byte(s, op);
}

/* One step of the borrow chain: below := word J < r J, or word J = r J and
   below. */
static int prs_step(Sink *s, uint32_t j) {
  return prs_word(s, j, OP_I64_EQ) && put_byte(s, OP_I32_AND) && prs_word(s, j, OP_I64_LT_U) &&
         put_byte(s, OP_I32_OR);
}

/* The i32 1 when the element at local PRS_AT (32 bytes, low byte first) is
   below r (canonical), else 0. */
static int prs_below(Sink *s) {
  return prs_word(s, 0, OP_I64_LT_U) && prs_step(s, 1) && prs_step(s, 2) && prs_step(s, 3);
}

/* Word J of out := local L. */
static int prs_put(Sink *s, uint32_t j, uint32_t l) {
  return base_of(s, PRS_OUT) && op2(s, OP_LOCAL_GET, l) && memarg(s, OP_I64_STORE, j);
}

/* parse(proof, count, log_k, rows, out) -> 0 or 7 (D256). A trap when log_k
   is outside 9 .. 26 (lig_params refuses it first). col = 48 + 160 k, cnt =
   col + 309 32 (rows + 4), sib = cnt + 4. 7 when count < sib; when a header
   word is not 2, log_k, rows, 309; when hashes (the u32 at cnt) is above
   309 (log_k + 2) or count - sib is not 32 hashes; when a q or column element
   (the bytes 48 to cnt, 32 for each) is not below r. Else out := [48, col,
   cnt, sib, hashes] (offsets from proof) and 0. */
static int part_lig_parse(Sink *s, const void *arg) {
  (void)arg;
  return i64_locals(s, PRS_LOCALS - PRS_COL) && op2(s, OP_LOCAL_GET, PRS_LOG) && i64_const(s, 9) &&
         put_byte(s, OP_I64_SUB) && i64_const(s, 17) && put_byte(s, OP_I64_GT_U) && fr_trap_if(s) &&
         i64_const(s, 160) && op2(s, OP_LOCAL_GET, PRS_LOG) && put_byte(s, OP_I64_SHL) && i64_const(s, 48) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, PRS_COL) && let_const(s, PRS_CNT, PRS_ROWS, OP_I64_ADD, 4) &&
         let_const(s, PRS_CNT, PRS_CNT, OP_I64_MUL, 9888) && let_local(s, PRS_CNT, PRS_CNT, OP_I64_ADD, PRS_COL) &&
         let_const(s, PRS_SIB, PRS_CNT, OP_I64_ADD, 4) && op2(s, OP_LOCAL_GET, PRS_COUNT) &&
         op2(s, OP_LOCAL_GET, PRS_SIB) && put_byte(s, OP_I64_LT_U) && prs_refuse_if(s) &&
         prs_u32(s, 0) && i64_const(s, 2) && put_byte(s, OP_I64_NE) && prs_refuse_if(s) &&
         prs_u32(s, 4) && op2(s, OP_LOCAL_GET, PRS_LOG) && put_byte(s, OP_I64_NE) && prs_refuse_if(s) &&
         prs_u32(s, 8) && op2(s, OP_LOCAL_GET, PRS_ROWS) && put_byte(s, OP_I64_NE) && prs_refuse_if(s) &&
         prs_u32(s, 12) && i64_const(s, 309) && put_byte(s, OP_I64_NE) && prs_refuse_if(s) &&
         mck_addr(s, PRS_PROOF, PRS_CNT, 0) && put_byte(s, OP_I32_WRAP_I64) && memarg32(s, OP_I64_LOAD32_U, 0) &&
         op2(s, OP_LOCAL_TEE, PRS_HASH) && op2(s, OP_LOCAL_GET, PRS_LOG) && i64_const(s, 2) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 309) && put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_GT_U) &&
         prs_refuse_if(s) && op2(s, OP_LOCAL_GET, PRS_COUNT) && op2(s, OP_LOCAL_GET, PRS_SIB) &&
         put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_GET, PRS_HASH) && i64_const(s, 5) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_NE) && prs_refuse_if(s) && let_const(s, PRS_AT, PRS_PROOF, OP_I64_ADD, 48) &&
         let_local(s, PRS_END, PRS_PROOF, OP_I64_ADD, PRS_CNT) && loop_head(s) && prs_below(s) &&
         put_byte(s, OP_I32_EQZ) && prs_refuse_if(s) && let_const(s, PRS_AT, PRS_AT, OP_I64_ADD, 32) &&
         while_local(s, PRS_AT, OP_I64_LT_U, PRS_END) && base_of(s, PRS_OUT) && i64_const(s, 48) &&
         memarg(s, OP_I64_STORE, 0) && prs_put(s, 1, PRS_COL) && prs_put(s, 2, PRS_CNT) &&
         prs_put(s, 3, PRS_SIB) && prs_put(s, 4, PRS_HASH) && i64_const(s, 0) && put_byte(s, OP_END);
}

/* The entry "parse" (D257): the words [count, log_k, rows, the proof bytes
   from address 24, 8 in each word, low byte first]; a trap when 8 nwords <
   count + 24; the block [6, the parse result, q, col, cnt, sib, hashes] at
   h (the last 5 words are written only when the result is 0). */
static int part_lig_parse_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot out_at = {1, 16};
  return i64_locals(s, 2) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
         mck_word(s, 0, 1) && i64_const(s, 24) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I64_LT_U) &&
         fr_trap_if(s) && heap_local(s) && let_const(s, 2, 1, OP_I64_ADD, 56) && grow_to(s, 2) &&
         base_of(s, 1) && i64_const(s, 24) && mck_word(s, 0, 1) && mck_word(s, 1, 1) && mck_word(s, 2, 1) &&
         slot_addr(s, out_at) && op2(s, OP_CALL, *kernel + LIG_TEST_PARSE) && memarg(s, OP_I64_STORE, 1) &&
         base_of(s, 1) && i64_const(s, 6) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_END);
}

/* frload (src, count, dst), D278: the COUNT elements of 32 bytes at SRC (the
   fr_put form; parse has refused each element that is not canonical) to the
   8-limb form at DST: limb i of an element = the u32 at its byte 4 i, as an
   i64 word (fr_get of lig.c). COUNT 0 writes nothing. */
enum { FRL_SRC, FRL_COUNT, FRL_DST, FRL_END };

static int part_lig_frload(Sink *s, const void *arg) {
  (void)arg;
  return i64_locals(s, 1) && op2(s, OP_LOCAL_GET, FRL_COUNT) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) &&
         let_const(s, FRL_END, FRL_COUNT, OP_I64_SHL, 5) && let_local(s, FRL_END, FRL_END, OP_I64_ADD, FRL_SRC) &&
         loop_head(s) && base_of(s, FRL_DST) && base_of(s, FRL_SRC) && memarg32(s, OP_I64_LOAD32_U, 0) &&
         memarg(s, OP_I64_STORE, 0) && let_const(s, FRL_SRC, FRL_SRC, OP_I64_ADD, 4) &&
         let_const(s, FRL_DST, FRL_DST, OP_I64_ADD, 8) && while_local(s, FRL_SRC, OP_I64_LT_U, FRL_END) &&
         put_byte(s, OP_END);
}

/* Word W of the verify frame F (D278, D281) whose address is in local L. */
static int vf_word(Sink *s, uint32_t l, uint32_t w) { return base_of(s, l) && memarg(s, OP_I64_LOAD, w); }

/* vhead (F) -> 0, 7 or 8, D278 (verify_run 870 to 897 of lig.c): parse (a
   code that is not 0 stops); frload of q and of the 309 open columns; fsdig
   (the digest goes to the seed2 cell) and fsroot (seed); fscols (seed2) and
   fsidx (idx; the buf cell is SEEN); the leaf of each column (rows + 4
   elements, from the proof bytes); check (root, log_k + 2, ...): 0 gives 8. */
enum { VH_F, VH_CODE, VH_J, VH_OUT, VH_SRC, VH_DST, VH_STEP };

static int part_lig_vhead(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return i64_locals(s, 6) && vf_word(s, VH_F, 26) && op2(s, OP_LOCAL_SET, VH_OUT) && vf_word(s, VH_F, 0) &&
         vf_word(s, VH_F, 1) && vf_word(s, VH_F, 8) && vf_word(s, VH_F, 13) && op2(s, OP_LOCAL_GET, VH_OUT) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_PARSE) && op2(s, OP_LOCAL_TEE, VH_CODE) && i64_const(s, 0) &&
         put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, VH_CODE) &&
         put_byte(s, OP_RETURN) && put_byte(s, OP_END) && vf_word(s, VH_F, 0) && i64_const(s, 48) &&
         put_byte(s, OP_I64_ADD) && vf_word(s, VH_F, 14) && i64_const(s, 5) && put_byte(s, OP_I64_MUL) &&
         vf_word(s, VH_F, 19) && op2(s, OP_CALL, *kernel + LIG_TEST_FRLOAD) && vf_word(s, VH_F, 0) &&
         base_of(s, VH_OUT) && memarg(s, OP_I64_LOAD, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, VH_SRC) &&
         vf_word(s, VH_F, 13) && i64_const(s, 4) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, VH_STEP) &&
         i64_const(s, 309) && put_byte(s, OP_I64_MUL) && vf_word(s, VH_F, 20) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FRLOAD) && vf_word(s, VH_F, 2) && vf_word(s, VH_F, 3) &&
         vf_word(s, VH_F, 16) && vf_word(s, VH_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_FSDIG) &&
         vf_word(s, VH_F, 16) && op2(s, OP_LOCAL_GET, VH_F) && i64_const(s, 64) && put_byte(s, OP_I64_ADD) &&
         vf_word(s, VH_F, 4) && vf_word(s, VH_F, 5) && vf_word(s, VH_F, 6) && vf_word(s, VH_F, 7) &&
         vf_word(s, VH_F, 0) && i64_const(s, 16) && put_byte(s, OP_I64_ADD) && vf_word(s, VH_F, 15) &&
         vf_word(s, VH_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_FSROOT) && vf_word(s, VH_F, 15) &&
         vf_word(s, VH_F, 0) && i64_const(s, 48) && put_byte(s, OP_I64_ADD) && vf_word(s, VH_F, 14) &&
         i64_const(s, 160) && put_byte(s, OP_I64_MUL) && vf_word(s, VH_F, 16) && vf_word(s, VH_F, 25) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSCOLS) && vf_word(s, VH_F, 16) && vf_word(s, VH_F, 10) &&
         vf_word(s, VH_F, 17) && vf_word(s, VH_F, 24) && vf_word(s, VH_F, 25) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSIDX) && vf_word(s, VH_F, 18) && op2(s, OP_LOCAL_TEE, VH_DST) &&
         i64_const(s, 9888) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VH_J) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, VH_SRC) && op2(s, OP_LOCAL_GET, VH_STEP) && op2(s, OP_LOCAL_GET, VH_DST) &&
         vf_word(s, VH_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_LEAF) &&
         let_const(s, VH_DST, VH_DST, OP_I64_ADD, 32) && mck_addr(s, VH_SRC, VH_STEP, 5) &&
         op2(s, OP_LOCAL_SET, VH_SRC) && while_local(s, VH_DST, OP_I64_LT_U, VH_J) && i64_const(s, 0) &&
         i64_const(s, 8) && vf_word(s, VH_F, 0) && i64_const(s, 16) && put_byte(s, OP_I64_ADD) &&
         vf_word(s, VH_F, 8) && i64_const(s, 2) && put_byte(s, OP_I64_ADD) && vf_word(s, VH_F, 17) &&
         i64_const(s, 309) && vf_word(s, VH_F, 18) && vf_word(s, VH_F, 0) && base_of(s, VH_OUT) &&
         memarg(s, OP_I64_LOAD, 3) && put_byte(s, OP_I64_ADD) && base_of(s, VH_OUT) && memarg(s, OP_I64_LOAD, 4) &&
         vf_word(s, VH_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_CHECK) && put_byte(s, OP_I32_WRAP_I64) &&
         put_byte(s, OP_SELECT) && put_byte(s, OP_END);
}

/* The entry helpers: local 3 = F, local 2 = the cursor of the scratch. */
static int vh_word(Sink *s, uint32_t i, uint32_t w) {
  return base_of(s, 3) && mck_word(s, i, 1) && memarg(s, OP_I64_STORE, w);
}

static int vh_at(Sink *s, uint32_t w) {
  return base_of(s, 3) && op2(s, OP_LOCAL_GET, 2) && memarg(s, OP_I64_STORE, w) && op2(s, OP_LOCAL_GET, 2);
}

static int vh_end(Sink *s) { return put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 2); }

static int vh_cell(Sink *s, uint32_t w, uint64_t bytes) { return vh_at(s, w) && i64_const(s, bytes) && vh_end(s); }

/* The entry "vhead", D278 D281: words [count, log_k, rows, l, n, vrows,
   trows, inputs, outputs, nwords, the inputs and the outputs (4 words each),
   the fsdig block words, the proof bytes (8 in each word, low byte first)]
   -> the block [350, code, seed2 (8 words), idx (309 words), q[0], q[5k - 1],
   col[0], the last col element (8 limb words each)] at h = 8n; F at h + 2816;
   the scratch from h + 3072. A trap when n is below 10 or not 10 + 4 inputs
   + 4 outputs + nwords + (count + 7) / 8. */
enum { VHE_OUT = 350, VHE_F = 2816, VHE_SCR = 3072 };

static int vh_frame(Sink *s, const uint32_t *kernel) {
  return i64_locals(s, 4) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, 10) && put_byte(s, OP_I64_LT_U) &&
         fr_trap_if(s) && mck_word(s, 7, 4) && mck_word(s, 8, 4) && put_byte(s, OP_I64_ADD) && mck_word(s, 9, 1) &&
         put_byte(s, OP_I64_ADD) && mck_word(s, 0, 1) && i64_const(s, 7) && put_byte(s, OP_I64_ADD) &&
         i64_const(s, 3) && put_byte(s, OP_I64_SHR_U) && put_byte(s, OP_I64_ADD) && i64_const(s, 10) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_I64_NE) && fr_trap_if(s) &&
         heap_local(s) && let_const(s, 3, 1, OP_I64_ADD, VHE_F) && let_const(s, 2, 1, OP_I64_ADD, VHE_SCR) &&
         grow_to(s, 2) && vh_word(s, 0, 1) && vh_word(s, 1, 8) && vh_word(s, 3, 9) && vh_word(s, 4, 10) &&
         vh_word(s, 5, 11) && vh_word(s, 6, 12) && vh_word(s, 2, 13) && vh_word(s, 7, 5) && vh_word(s, 8, 7) &&
         vh_word(s, 9, 3) && base_of(s, 3) && i64_const(s, 1) && mck_word(s, 1, 1) && put_byte(s, OP_I64_SHL) &&
         memarg(s, OP_I64_STORE, 14) && base_of(s, 3) && mck_word(s, 7, 32) && mck_word(s, 8, 32) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 80) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 4) &&
         memarg(s, OP_I64_STORE, 2) && base_of(s, 3) && op2(s, OP_LOCAL_GET, 4) && mck_word(s, 9, 8) &&
         put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0) && vh_at(s, 4) && mck_word(s, 7, 64) && vh_end(s) &&
         vh_at(s, 6) && mck_word(s, 8, 64) && vh_end(s) && vh_cell(s, 15, 64) && vh_cell(s, 16, 64) &&
         vh_cell(s, 17, 2472) && vh_cell(s, 18, 9888) && vh_at(s, 19) && vf_word(s, 3, 14) && i64_const(s, 320) &&
         put_byte(s, OP_I64_MUL) && vh_end(s) && vh_at(s, 20) && mck_word(s, 2, 1) && i64_const(s, 4) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 309 * 64) && put_byte(s, OP_I64_MUL) && vh_end(s) &&
         vh_cell(s, 21, 309 * 64) && vh_cell(s, 22, 309 * 64) && vh_at(s, 23) && mck_word(s, 2, 1) &&
         mck_word(s, 3, 1) && put_byte(s, OP_I64_MUL) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && vh_end(s) &&
         vh_at(s, 24) && mck_word(s, 4, 64) && vh_end(s) && vh_at(s, 25) && mck_word(s, 9, 4) && mck_word(s, 7, 32) &&
         put_byte(s, OP_I64_ADD) && mck_word(s, 8, 32) && put_byte(s, OP_I64_ADD) && mck_word(s, 2, 32) &&
         put_byte(s, OP_I64_ADD) && vf_word(s, 3, 14) && i64_const(s, 160) && put_byte(s, OP_I64_MUL) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 14336) && put_byte(s, OP_I64_ADD) && vh_end(s) &&
         vh_cell(s, 26, 40) && vh_cell(s, 27, 64) && vh_cell(s, 28, 64) && grow_to(s, 2) && i64_const(s, 80) &&
         mck_word(s, 7, 1) && vf_word(s, 3, 4) && op2(s, OP_CALL, *kernel + LIG_TEST_FRLOAD) && mck_word(s, 7, 32) &&
         i64_const(s, 80) && put_byte(s, OP_I64_ADD) && mck_word(s, 8, 1) && vf_word(s, 3, 6) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FRLOAD);
}

/* The entry "vhead", D278 D281: the words of vh_frame -> the block above. */
static int part_lig_vhead_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot seed2_at = {1, 16};
  Slot idx_at = {1, 80};
  Slot q0_at = {1, 2552};
  Slot qn_at = {1, 2616};
  Slot c0_at = {1, 2680};
  Slot cn_at = {1, 2744};
  return vh_frame(s, kernel) && base_of(s, 1) && op2(s, OP_LOCAL_GET, 3) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VHEAD) && memarg(s, OP_I64_STORE, 1) && base_of(s, 1) &&
         i64_const(s, VHE_OUT) && memarg(s, OP_I64_STORE, 0) && slot_addr(s, seed2_at) && vf_word(s, 3, 16) &&
         i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && slot_addr(s, idx_at) &&
         vf_word(s, 3, 17) && i64_const(s, 2472) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         slot_addr(s, q0_at) && vf_word(s, 3, 19) && i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         slot_addr(s, qn_at) && vf_word(s, 3, 19) && vf_word(s, 3, 14) && i64_const(s, 320) &&
         put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) && i64_const(s, 64) && put_byte(s, OP_I64_SUB) &&
         i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && slot_addr(s, c0_at) && vf_word(s, 3, 20) &&
         i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && slot_addr(s, cn_at) && vf_word(s, 3, 21) &&
         i64_const(s, 64) && put_byte(s, OP_I64_SUB) && i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* frpow (base, e, out), D278 D285: out = base^e for e below 2^32. OUT is a
   block of 4 elements (Q-S8-10): 0 the result (canonical), 1 x = base R, 2
   the factor, 3 acc = base^t R. acc starts at mont(R^2, 1) = R; for the bits
   31 down to 0: acc = mont(acc, acc), then acc = mont(acc, x) when the bit
   is 1 (32 fixed rounds); out 0 = mont(acc, 1). */
enum { FP_BASE, FP_E, FP_OUT, FP_J, FP_END };

static int part_lig_frpow(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot x = element(FP_OUT, 1);
  Slot factor = element(FP_OUT, 2);
  Slot acc = element(FP_OUT, 3);
  return i64_locals(s, 2) && store_element(s, factor, fr_r_squared()) &&
         call3(s, mul, x, element(FP_BASE, 0), factor) && store_element(s, element(FP_OUT, 0), fr_small(1)) &&
         call3(s, mul, acc, factor, element(FP_OUT, 0)) && i64_const(s, 32) && op2(s, OP_LOCAL_SET, FP_END) &&
         loop_head(s) && call3(s, mul, acc, acc, acc) && op2(s, OP_LOCAL_GET, FP_E) && i64_const(s, 31) &&
         op2(s, OP_LOCAL_GET, FP_J) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_SHR_U) && i64_const(s, 1) &&
         put_byte(s, OP_I64_AND) && put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         call3(s, mul, acc, acc, x) && put_byte(s, OP_END) && let_const(s, FP_J, FP_J, OP_I64_ADD, 1) &&
         while_local(s, FP_J, OP_I64_LT_U, FP_END) && store_element(s, factor, fr_small(1)) &&
         call3(s, mul, element(FP_OUT, 0), acc, factor) && put_byte(s, OP_END);
}

/* veta (F) -> 0, D278 (the eta loop of lig.c): log = log_k + 2 (a trap
   above 28); ROOTS on the work block at F 25 (2112 bytes); w = the root at
   work + 64 log, canonical; five = mont(5, R^2) = 5 R; for j below 309:
   frpow (w, idx j, block), eta j (F 21) = mont(block 0, five) = 5 w^idx_j.
   The cells after the work block: w, five, block (4 elements), one. */
enum { VE_F, VE_WORK, VE_ROOT, VE_IDX, VE_END, VE_ETA };

static int part_lig_veta(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot w = {VE_WORK, 2112};
  Slot five = {VE_WORK, 2176};
  Slot block = {VE_WORK, 2240};
  Slot one = {VE_WORK, 2496};
  return i64_locals(s, 5) && vf_word(s, VE_F, 8) && i64_const(s, 2) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, VE_ROOT) && adicity_guard(s, VE_ROOT) && vf_word(s, VE_F, 25) &&
         op2(s, OP_LOCAL_TEE, VE_WORK) && op2(s, OP_CALL, *kernel + LIG_TEST_ROOTS) &&
         let_const(s, VE_ROOT, VE_ROOT, OP_I64_SHL, 6) && let_local(s, VE_ROOT, VE_ROOT, OP_I64_ADD, VE_WORK) &&
         store_element(s, one, fr_small(1)) && call3(s, mul, w, element(VE_ROOT, 0), one) &&
         store_element(s, five, fr_small(5)) && store_element(s, block, fr_r_squared()) &&
         call3(s, mul, five, five, block) && vf_word(s, VE_F, 17) && op2(s, OP_LOCAL_TEE, VE_IDX) &&
         i64_const(s, 2472) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VE_END) && vf_word(s, VE_F, 21) &&
         op2(s, OP_LOCAL_SET, VE_ETA) && loop_head(s) && slot_addr(s, w) && base_of(s, VE_IDX) &&
         memarg(s, OP_I64_LOAD, 0) && slot_addr(s, block) && op2(s, OP_CALL, *kernel + LIG_TEST_FRPOW) &&
         call3(s, mul, element(VE_ETA, 0), block, five) && let_const(s, VE_IDX, VE_IDX, OP_I64_ADD, 8) &&
         let_const(s, VE_ETA, VE_ETA, OP_I64_ADD, 64) && while_local(s, VE_IDX, OP_I64_LT_U, VE_END) &&
         i64_const(s, 0) && put_byte(s, OP_END);
}

/* agree (q, terms, F) -> 1 or 0, D278 (agrees of lig.c): for j below 309,
   horner (q, terms, eta j) == acc j (F 22). x = mont(eta j, R^2) = eta j R;
   acc = 0; for i = terms down to 1: acc = mont(acc, x) = acc eta j (stays
   canonical), acc = acc + q[i - 1]. 0 at the first limb difference. The
   cells at F 25: x, acc, R^2. */
enum { AG_Q, AG_TERMS, AG_F, AG_ETA, AG_ACC, AG_END, AG_I, AG_SCR };

static int part_lig_agree(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot x = {AG_SCR, 0};
  Slot acc = {AG_SCR, 64};
  Slot r2 = {AG_SCR, 128};
  unsigned k;
  int ok = i64_locals(s, 5) && vf_word(s, AG_F, 25) && op2(s, OP_LOCAL_SET, AG_SCR) &&
           store_element(s, r2, fr_r_squared()) && vf_word(s, AG_F, 22) && op2(s, OP_LOCAL_SET, AG_ACC) &&
           vf_word(s, AG_F, 21) && op2(s, OP_LOCAL_TEE, AG_ETA) && i64_const(s, 309 * 64) &&
           put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, AG_END) && loop_head(s) &&
           call3(s, mul, x, element(AG_ETA, 0), r2) && store_element(s, acc, fr_small(0)) &&
           op2(s, OP_LOCAL_GET, AG_TERMS) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
           put_byte(s, TYPE_EMPTY) && let_const(s, AG_I, AG_TERMS, OP_I64_SHL, 6) &&
           let_local(s, AG_I, AG_I, OP_I64_ADD, AG_Q) && loop_head(s) && call3(s, mul, acc, acc, x) &&
           let_const(s, AG_I, AG_I, OP_I64_SUB, 64) && call3(s, *kernel + KERNEL_ADD, acc, acc, element(AG_I, 0)) &&
           while_local(s, AG_I, OP_I64_GT_U, AG_Q) && put_byte(s, OP_END);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, AG_SCR) && memarg(s, OP_I64_LOAD, 8u + k) && base_of(s, AG_ACC) && memarg(s, OP_I64_LOAD, k) &&
         put_byte(s, OP_I64_NE) && (k == 0 || put_byte(s, OP_I32_OR));
  return ok && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, 0) && put_byte(s, OP_RETURN) &&
         put_byte(s, OP_END) && let_const(s, AG_ETA, AG_ETA, OP_I64_ADD, 64) &&
         let_const(s, AG_ACC, AG_ACC, OP_I64_ADD, 64) && while_local(s, AG_ETA, OP_I64_LT_U, AG_END) &&
         i64_const(s, 1) && put_byte(s, OP_END);
}

/* The vprox column loop: COL := F 20 + 64 ROW (local ROW), ACC := F 22. */
enum { VP_F, VP_STEP, VP_COL, VP_ACC, VP_END, VP_R, VP_ROWS, VP_SCR };

static int vp_start(Sink *s, uint32_t row) {
  return vf_word(s, VP_F, 20) && op2(s, OP_LOCAL_GET, row) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VP_COL) && vf_word(s, VP_F, 22) &&
         op2(s, OP_LOCAL_SET, VP_ACC);
}

/* The end of a column loop body: the next column and the next acc. */
static int vp_next(Sink *s) {
  return let_local(s, VP_COL, VP_COL, OP_I64_ADD, VP_STEP) && let_const(s, VP_ACC, VP_ACC, OP_I64_ADD, 64) &&
         while_local(s, VP_ACC, OP_I64_LT_U, VP_END);
}

/* vprox (F) -> 0 or 9, D278 (check_prox of lig.c): len = rows + 4; acc j =
   col[j len + rows]; for r below rows: ch = fsch (seed F 15, DOM_PROX 0, r),
   ch R = mont(ch, R^2), acc j = acc j + mont(ch R, col[j len + r]); then
   agree (F 19, k, F) gives 0, else 9. The cells at F 25: ch, ch R, R^2, the
   product, the fsch buf (FCH_BYTES). */
static int part_lig_vprox(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot ch = {VP_SCR, 0};
  Slot ch_r = {VP_SCR, 64};
  Slot r2 = {VP_SCR, 128};
  Slot tmp = {VP_SCR, 192};
  Slot buf = {VP_SCR, 256};
  return i64_locals(s, 7) && vf_word(s, VP_F, 13) && op2(s, OP_LOCAL_TEE, VP_ROWS) && i64_const(s, 4) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, VP_STEP) &&
         vf_word(s, VP_F, 25) && op2(s, OP_LOCAL_SET, VP_SCR) && vf_word(s, VP_F, 22) && i64_const(s, 309 * 64) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VP_END) && vp_start(s, VP_ROWS) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, VP_ACC) && op2(s, OP_LOCAL_GET, VP_COL) && i64_const(s, 64) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && vp_next(s) && store_element(s, r2, fr_r_squared()) &&
         op2(s, OP_LOCAL_GET, VP_ROWS) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && loop_head(s) && vf_word(s, VP_F, 15) && i64_const(s, 0) &&
         op2(s, OP_LOCAL_GET, VP_R) && slot_addr(s, ch) && slot_addr(s, buf) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSCH) && call3(s, mul, ch_r, ch, r2) && vp_start(s, VP_R) &&
         loop_head(s) && call3(s, mul, tmp, ch_r, element(VP_COL, 0)) &&
         call3(s, *kernel + KERNEL_ADD, element(VP_ACC, 0), element(VP_ACC, 0), tmp) && vp_next(s) &&
         let_const(s, VP_R, VP_R, OP_I64_ADD, 1) && while_local(s, VP_R, OP_I64_LT_U, VP_ROWS) &&
         put_byte(s, OP_END) && i64_const(s, 0) && i64_const(s, 9) && vf_word(s, VP_F, 19) &&
         vf_word(s, VP_F, 14) && op2(s, OP_LOCAL_GET, VP_F) && op2(s, OP_CALL, *kernel + LIG_TEST_AGREE) &&
         put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_SELECT) && put_byte(s, OP_END);
}

/* frpow (the entry, D278): [base (4 words, the frinv form), e] -> [4,
   base^e] (the fr_block form). Elements of the heap at h = 8n: 0 base, 1 to
   4 the OUT block of frpow; the block at h + 320. A trap when n is not 5. */
static int part_lig_frpow_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  unsigned q;
  int ok = i64_locals(s, 2) && count_guard(s, FR_WORDS + 1u) && heap_local(s);
  for (q = 0; q < FR_WORDS && ok; q++)
    ok = i32_const(s, 0) && memarg(s, OP_I64_LOAD, q) && op2(s, OP_LOCAL_SET, 2) && store_split(s, 1, 2u * q, 2);
  return ok && slot_addr(s, element(1, 0)) && mck_word(s, FR_WORDS, 1) && slot_addr(s, element(1, 1)) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FRPOW) && fr_block(s, 1, 40) && put_byte(s, OP_END);
}

/* The entry "vprox", D278 D285: the words of vh_frame; vhead, veta and vprox
   (a code that is not 0 stops) -> the block [2473, code, eta (309 elements,
   8 limb words each)] at h (Q-S8-10); the eta words are not defined when
   the code is not 0. */
enum { VPE_OUT = 2473 };

static int part_lig_vprox_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  Slot eta_at = {1, 16};
  return vh_frame(s, kernel) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VHEAD) &&
         op2(s, OP_LOCAL_TEE, 4) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VETA) && op2(s, OP_LOCAL_TEE, 4) &&
         put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 3) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VPROX) && op2(s, OP_LOCAL_SET, 4) && put_byte(s, OP_END) &&
         put_byte(s, OP_END) && base_of(s, 1) && op2(s, OP_LOCAL_GET, 4) && memarg(s, OP_I64_STORE, 1) &&
         base_of(s, 1) && i64_const(s, VPE_OUT) && memarg(s, OP_I64_STORE, 0) && slot_addr(s, eta_at) &&
         vf_word(s, 3, 21) && i64_const(s, 309 * 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* vquad (F) -> 0, 12 or 13, D278 (check_quad of lig.c): q2 = F 19 + 64 (3 k);
   buf (F 24) i = q2[i] + q2[i + k] for i below k; ntt (buf, log_k); 12 when
   buf i is not 0 for an i below l. acc j = col[j len + rows + 2]; for r
   below trows: rho = fsch (seed F 15, DOM_QUAD 2, r), rho R = mont(rho,
   R^2); for each column j, c = col[j len + vrows + r]: t = mont(mont(c[0],
   R^2), c[trows]) - c[2 trows], acc j = acc j + mont(rho R, t); then agree
   (q2, 2 k, F) gives 0, else 13. ntt (buf, log_k, W) with ROOTS on the
   work block W at F 25 (2112 bytes); the cells after W: rho, rho R, R^2,
   t, x R, the fsch buf. The first 5 locals are those of vp_start and
   vp_next. */
enum { VQ_F, VQ_STEP, VQ_COL, VQ_ACC, VQ_END, VQ_R, VQ_ROWS, VQ_SCR, VQ_Q2, VQ_I, VQ_KB, VQ_Y, VQ_Z, VQ_TB };
enum { VQW_L = 9, VQW_VROWS = 11, VQW_TROWS = 12 };

static int part_lig_vquad(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL;
  Slot rho = {VQ_SCR, 2112};
  Slot rho_r = {VQ_SCR, 2176};
  Slot r2 = {VQ_SCR, 2240};
  Slot t = {VQ_SCR, 2304};
  Slot x_r = {VQ_SCR, 2368};
  Slot buf = {VQ_SCR, 2432};
  unsigned k;
  int ok = i64_locals(s, 13) && vf_word(s, VQ_F, 14) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) &&
           op2(s, OP_LOCAL_SET, VQ_KB) && vf_word(s, VQ_F, 19) && op2(s, OP_LOCAL_GET, VQ_KB) && i64_const(s, 3) &&
           put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, VQ_Q2) &&
           op2(s, OP_LOCAL_SET, VQ_COL) && let_local(s, VQ_ACC, VQ_Q2, OP_I64_ADD, VQ_KB) && vf_word(s, VQ_F, 24) &&
           op2(s, OP_LOCAL_TEE, VQ_I) && op2(s, OP_LOCAL_GET, VQ_KB) && put_byte(s, OP_I64_ADD) &&
           op2(s, OP_LOCAL_SET, VQ_END) && loop_head(s) &&
           call3(s, *kernel + KERNEL_ADD, element(VQ_I, 0), element(VQ_COL, 0), element(VQ_ACC, 0)) &&
           let_const(s, VQ_COL, VQ_COL, OP_I64_ADD, 64) && let_const(s, VQ_ACC, VQ_ACC, OP_I64_ADD, 64) &&
           let_const(s, VQ_I, VQ_I, OP_I64_ADD, 64) && while_local(s, VQ_I, OP_I64_LT_U, VQ_END) &&
           vf_word(s, VQ_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_ROOTS) && vf_word(s, VQ_F, 24) &&
           vf_word(s, VQ_F, 8) && vf_word(s, VQ_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_NTT) &&
           vf_word(s, VQ_F, 24) && op2(s, OP_LOCAL_TEE, VQ_I) && vf_word(s, VQ_F, VQW_L) && i64_const(s, 6) &&
           put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VQ_END) && loop_head(s);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, VQ_I) && memarg(s, OP_I64_LOAD, k) && (k == 0 || put_byte(s, OP_I64_OR));
  return ok && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         i64_const(s, 12) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) &&
         let_const(s, VQ_I, VQ_I, OP_I64_ADD, 64) && while_local(s, VQ_I, OP_I64_LT_U, VQ_END) &&
         vf_word(s, VQ_F, 13) && op2(s, OP_LOCAL_TEE, VQ_ROWS) && i64_const(s, 4) && put_byte(s, OP_I64_ADD) &&
         i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, VQ_STEP) && vf_word(s, VQ_F, 25) &&
         op2(s, OP_LOCAL_SET, VQ_SCR) && vf_word(s, VQ_F, 22) && i64_const(s, 309 * 64) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, VQ_END) && let_const(s, VQ_R, VQ_ROWS, OP_I64_ADD, 2) && vp_start(s, VQ_R) &&
         loop_head(s) && op2(s, OP_LOCAL_GET, VQ_ACC) && op2(s, OP_LOCAL_GET, VQ_COL) && i64_const(s, 64) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && vp_next(s) && store_element(s, r2, fr_r_squared()) &&
         vf_word(s, VQ_F, VQW_TROWS) && op2(s, OP_LOCAL_TEE, VQ_ROWS) && i64_const(s, 6) &&
         put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, VQ_TB) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, VQ_R) &&
         op2(s, OP_LOCAL_GET, VQ_ROWS) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && loop_head(s) && vf_word(s, VQ_F, 15) && i64_const(s, 2) &&
         op2(s, OP_LOCAL_GET, VQ_R) && slot_addr(s, rho) && slot_addr(s, buf) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_FSCH) && call3(s, mul, rho_r, rho, r2) && vf_word(s, VQ_F, VQW_VROWS) &&
         op2(s, OP_LOCAL_GET, VQ_R) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VQ_I) && vp_start(s, VQ_I) &&
         loop_head(s) && let_local(s, VQ_Y, VQ_COL, OP_I64_ADD, VQ_TB) &&
         let_local(s, VQ_Z, VQ_Y, OP_I64_ADD, VQ_TB) && call3(s, mul, x_r, element(VQ_COL, 0), r2) &&
         call3(s, mul, t, x_r, element(VQ_Y, 0)) &&
         call3(s, *kernel + LIG_TEST_SUB, t, t, element(VQ_Z, 0)) && call3(s, mul, t, t, rho_r) &&
         call3(s, *kernel + KERNEL_ADD, element(VQ_ACC, 0), element(VQ_ACC, 0), t) && vp_next(s) &&
         let_const(s, VQ_R, VQ_R, OP_I64_ADD, 1) && while_local(s, VQ_R, OP_I64_LT_U, VQ_ROWS) &&
         put_byte(s, OP_END) && i64_const(s, 0) && i64_const(s, 13) && op2(s, OP_LOCAL_GET, VQ_Q2) &&
         vf_word(s, VQ_F, 14) && i64_const(s, 1) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, VQ_F) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_AGREE) && put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_SELECT) &&
         put_byte(s, OP_END);
}

/* The entry "vquad", D278: the words of vh_frame; vhead, veta and vquad (a
   code that is not 0 stops) -> the block [1, code] at h. */
static int part_lig_vquad_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return vh_frame(s, kernel) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VHEAD) &&
         op2(s, OP_LOCAL_TEE, 4) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VETA) && op2(s, OP_LOCAL_TEE, 4) &&
         put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 3) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VQUAD) && op2(s, OP_LOCAL_SET, 4) && put_byte(s, OP_END) &&
         put_byte(s, OP_END) && base_of(s, 1) && op2(s, OP_LOCAL_GET, 4) && memarg(s, OP_I64_STORE, 1) &&
         base_of(s, 1) && i64_const(s, 1) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_END);
}

/* lwalk (F) -> 0, D274 step 3b, D287, D289 (linear of lig.c 281 to 336):
   lin (F 23, rows l elements) gets zeros, then the linear walk with sigma at
   F 27 and rhs at F 28 (zeroed first). The code words: at F 2 the 5 header
   words (inputs, weights, outputs, vals, instrs: circuit_digest of lig.c),
   then the code to F 2 + 8 nwords (one u32 in each i64 word). s = sigma; for
   each input i (F 5 of them, the input cell F 4): lin[at] += s, rhs += s
   input[i], s *= sigma, at++; at += weights; then instrs steps: CONST
   (lin[at] += s, rhs += s konst, konst = the FR_LIMBS words after the tag),
   ADD, SUB, MUL (x, y, z at lin + (vrows + {0, 1, 2} trows) l + t), OUT
   (lin[at] += s, rhs += s output[a], a below F 7) and EQ as in linear;
   REFUSE: no change; then s *= sigma and at++ (not for EQ). A bad step (the
   end of the code, a short step, an unknown tag, a or b not below at) stops
   the walk. s *= sigma is mont(s, sigma R); s v is mont(mont(s, R^2), v).
   The cells after W (F 25): R^2, sigma R, s, t (2112 to 2367). The locals
   AT, X, A and B hold byte addresses (AT = lin + 64 at). */
enum { LWK_F, LWK_SCR, LWK_LIN, LWK_AT, LWK_X, LWK_TB, LWK_PC, LWK_END, LWK_I, LWK_N, LWK_TAG, LWK_A, LWK_B,
       LWK_SG, LWK_RH, LWK_LEN, LWK_Y };
/* The tag numbers of ZkTag (zk.h; wasm.c does not include zk.h). */
enum { LWK_CONST = 1, LWK_ADD = 2, LWK_SUB = 3, LWK_MUL = 4, LWK_OUT = 5, LWK_EQ = 6 };

/* Stop the walk (return 0) when the i32 on the stack is not 0. */
static int lwk_stop(Sink *s) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, 0) && put_byte(s, OP_RETURN) &&
         put_byte(s, OP_END);
}

/* The block "if TAG = tag" (OP_END closes it). */
static int lwk_tag(Sink *s, unsigned tag) {
  return op2(s, OP_LOCAL_GET, LWK_TAG) && i64_const(s, tag) && put_byte(s, OP_I64_EQ) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY);
}

/* A = lin + 64 a, B = lin + 64 b; stop when A or B is not below AT. */
static int lwk_ab(Sink *s) {
  return let_const(s, LWK_A, LWK_A, OP_I64_SHL, 6) && let_local(s, LWK_A, LWK_A, OP_I64_ADD, LWK_LIN) &&
         let_const(s, LWK_B, LWK_B, OP_I64_SHL, 6) && let_local(s, LWK_B, LWK_B, OP_I64_ADD, LWK_LIN) &&
         op2(s, OP_LOCAL_GET, LWK_A) && op2(s, OP_LOCAL_GET, LWK_AT) && put_byte(s, OP_I64_GE_U) && lwk_stop(s) &&
         op2(s, OP_LOCAL_GET, LWK_B) && op2(s, OP_LOCAL_GET, LWK_AT) && put_byte(s, OP_I64_GE_U) && lwk_stop(s);
}

static int part_lig_lwalk(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL, kadd = *kernel + KERNEL_ADD, ksub = *kernel + LIG_TEST_SUB;
  Slot r2 = {LWK_SCR, 2112};
  Slot sig_r = {LWK_SCR, 2176};
  Slot sv = {LWK_SCR, 2240};
  Slot t = {LWK_SCR, 2304};
  Slot sigma = {LWK_SG, 0};
  Slot rhs = {LWK_RH, 0};
  Slot at = {LWK_AT, 0};
  Slot konst = {LWK_PC, 8};
  return i64_locals(s, 16) && vf_word(s, LWK_F, 25) && op2(s, OP_LOCAL_SET, LWK_SCR) && vf_word(s, LWK_F, 27) &&
         op2(s, OP_LOCAL_SET, LWK_SG) && vf_word(s, LWK_F, 28) && op2(s, OP_LOCAL_SET, LWK_RH) &&
         vf_word(s, LWK_F, 23) && op2(s, OP_LOCAL_TEE, LWK_LIN) && op2(s, OP_LOCAL_TEE, LWK_I) &&
         op2(s, OP_LOCAL_SET, LWK_AT) && vf_word(s, LWK_F, 13) && vf_word(s, LWK_F, 9) && put_byte(s, OP_I64_MUL) &&
         i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, LWK_LIN) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, LWK_N) && loop_head(s) && base_of(s, LWK_I) && i64_const(s, 0) &&
         memarg(s, OP_I64_STORE, 0) && let_const(s, LWK_I, LWK_I, OP_I64_ADD, 8) &&
         while_local(s, LWK_I, OP_I64_LT_U, LWK_N) && vf_word(s, LWK_F, 11) && vf_word(s, LWK_F, 9) &&
         put_byte(s, OP_I64_MUL) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, LWK_LIN) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, LWK_X) && vf_word(s, LWK_F, 12) && vf_word(s, LWK_F, 9) &&
         put_byte(s, OP_I64_MUL) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, LWK_TB) &&
         store_element(s, r2, fr_r_squared()) && call3(s, mul, sig_r, sigma, r2) && slot_addr(s, sv) &&
         slot_addr(s, sigma) && i64_const(s, 64) && op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) &&
         store_element(s, rhs, fr_small(0)) && vf_word(s, LWK_F, 4) && op2(s, OP_LOCAL_TEE, LWK_I) &&
         vf_word(s, LWK_F, 5) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, LWK_N) && vf_word(s, LWK_F, 5) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && loop_head(s) && call3(s, kadd, at, at, sv) &&
         call3(s, mul, t, sv, r2) && call3(s, mul, t, t, element(LWK_I, 0)) && call3(s, kadd, rhs, rhs, t) &&
         call3(s, mul, sv, sv, sig_r) && let_const(s, LWK_AT, LWK_AT, OP_I64_ADD, 64) &&
         let_const(s, LWK_I, LWK_I, OP_I64_ADD, 64) && while_local(s, LWK_I, OP_I64_LT_U, LWK_N) &&
         put_byte(s, OP_END) && vf_word(s, LWK_F, 2) && op2(s, OP_LOCAL_TEE, LWK_PC) && vf_word(s, LWK_F, 3) &&
         i64_const(s, 3) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, LWK_END) &&
         base_of(s, LWK_PC) && memarg(s, OP_I64_LOAD, 1) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) &&
         op2(s, OP_LOCAL_GET, LWK_AT) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, LWK_AT) &&
         base_of(s, LWK_PC) && memarg(s, OP_I64_LOAD, 4) && op2(s, OP_LOCAL_SET, LWK_N) &&
         let_const(s, LWK_PC, LWK_PC, OP_I64_ADD, 40) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, LWK_I) &&
         op2(s, OP_LOCAL_GET, LWK_N) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && loop_head(s) && op2(s, OP_LOCAL_GET, LWK_PC) && op2(s, OP_LOCAL_GET, LWK_END) &&
         put_byte(s, OP_I64_GE_U) && lwk_stop(s) && base_of(s, LWK_PC) && memarg(s, OP_I64_LOAD, 0) &&
         op2(s, OP_LOCAL_TEE, LWK_TAG) && i64_const(s, 1) && put_byte(s, OP_I64_SUB) && i64_const(s, 7) &&
         put_byte(s, OP_I64_GE_U) && lwk_stop(s) && i64_const(s, 8 + 8 * FR_LIMBS) && i64_const(s, 24) &&
         op2(s, OP_LOCAL_GET, LWK_TAG) && i64_const(s, LWK_CONST) && put_byte(s, OP_I64_EQ) &&
         put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_TEE, LWK_LEN) && op2(s, OP_LOCAL_GET, LWK_END) &&
         op2(s, OP_LOCAL_GET, LWK_PC) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_GT_U) && lwk_stop(s) &&
         base_of(s, LWK_PC) && memarg(s, OP_I64_LOAD, 1) && op2(s, OP_LOCAL_SET, LWK_A) && base_of(s, LWK_PC) &&
         memarg(s, OP_I64_LOAD, 2) && op2(s, OP_LOCAL_SET, LWK_B) && lwk_tag(s, LWK_CONST) &&
         call3(s, kadd, at, at, sv) && call3(s, mul, t, sv, r2) && call3(s, mul, t, t, konst) &&
         call3(s, kadd, rhs, rhs, t) && put_byte(s, OP_END) && lwk_tag(s, LWK_ADD) && lwk_ab(s) &&
         call3(s, kadd, at, at, sv) && call3(s, ksub, element(LWK_A, 0), element(LWK_A, 0), sv) &&
         call3(s, ksub, element(LWK_B, 0), element(LWK_B, 0), sv) && put_byte(s, OP_END) && lwk_tag(s, LWK_SUB) &&
         lwk_ab(s) && call3(s, kadd, at, at, sv) && call3(s, ksub, element(LWK_A, 0), element(LWK_A, 0), sv) &&
         call3(s, kadd, element(LWK_B, 0), element(LWK_B, 0), sv) && put_byte(s, OP_END) && lwk_tag(s, LWK_MUL) &&
         lwk_ab(s) && call3(s, kadd, element(LWK_X, 0), element(LWK_X, 0), sv) &&
         call3(s, ksub, element(LWK_A, 0), element(LWK_A, 0), sv) && call3(s, mul, sv, sv, sig_r) &&
         let_local(s, LWK_Y, LWK_X, OP_I64_ADD, LWK_TB) && call3(s, kadd, element(LWK_Y, 0), element(LWK_Y, 0), sv) &&
         call3(s, ksub, element(LWK_B, 0), element(LWK_B, 0), sv) && call3(s, mul, sv, sv, sig_r) &&
         let_local(s, LWK_Y, LWK_Y, OP_I64_ADD, LWK_TB) && call3(s, kadd, element(LWK_Y, 0), element(LWK_Y, 0), sv) &&
         call3(s, ksub, at, at, sv) && let_const(s, LWK_X, LWK_X, OP_I64_ADD, 64) && put_byte(s, OP_END) &&
         lwk_tag(s, LWK_OUT) && op2(s, OP_LOCAL_GET, LWK_A) && vf_word(s, LWK_F, 7) && put_byte(s, OP_I64_GE_U) &&
         lwk_stop(s) && let_const(s, LWK_A, LWK_A, OP_I64_SHL, 6) && vf_word(s, LWK_F, 6) &&
         op2(s, OP_LOCAL_GET, LWK_A) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, LWK_A) &&
         call3(s, kadd, at, at, sv) && call3(s, mul, t, sv, r2) && call3(s, mul, t, t, element(LWK_A, 0)) &&
         call3(s, kadd, rhs, rhs, t) && put_byte(s, OP_END) && lwk_tag(s, LWK_EQ) && lwk_ab(s) &&
         call3(s, kadd, element(LWK_A, 0), element(LWK_A, 0), sv) &&
         call3(s, ksub, element(LWK_B, 0), element(LWK_B, 0), sv) && put_byte(s, OP_END) &&
         call3(s, mul, sv, sv, sig_r) && i64_const(s, 64) && i64_const(s, 0) && op2(s, OP_LOCAL_GET, LWK_TAG) &&
         i64_const(s, LWK_EQ) && put_byte(s, OP_I64_NE) && put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_GET, LWK_AT) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, LWK_AT) && let_local(s, LWK_PC, LWK_PC, OP_I64_ADD, LWK_LEN) &&
         let_const(s, LWK_I, LWK_I, OP_I64_ADD, 1) && while_local(s, LWK_I, OP_I64_LT_U, LWK_N) &&
         put_byte(s, OP_END) && i64_const(s, 0) && put_byte(s, OP_END);
}

/* vlsum (F) -> 0, 10 or 11, D278, D287 (check_linear of lig.c 810 to 830):
   sigma = fsch (seed F 15, DOM_LIN 1, 0) at F 27; lwalk (F) gives lin (F
   23) and rhs (F 28); q1 = F 19 + 64 k; 10 when k (q1[0] + q1[k]) is not
   rhs (k = F 14 as an element, k R = mont(k, R^2); the 8-limb OR test of
   the difference). acc j = col[j len + rows + 1]; ROOTS on W (F 25); for r
   below rows: buf (F 24) = n zeros, then the l elements at lin + r l; intt
   (buf, log_k, W); coset_ntt (buf, log_k + LIG_RATE_LOG, W); for each
   column j: acc j = acc j + mont(mont(buf[idx j], R^2), col[j len + r])
   (idx j = the i64 word j at F 17); then agree (q1, 2 k, F) gives 0, else
   11. The cells after W (lwalk has 2112 to 2367): R^2, k, k R, t, the fsch
   buf. The first 5 locals are those of vp_start and vp_next. */
enum { VLS_F, VLS_STEP, VLS_COL, VLS_ACC, VLS_END, VLS_R, VLS_ROWS, VLS_SCR, VLS_Q1, VLS_I, VLS_KB, VLS_LROW,
       VLS_IDX, VLS_BEND, VLS_LB, VLS_RH };

static int part_lig_vlsum(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  uint32_t mul = *kernel + KERNEL_MUL, kadd = *kernel + KERNEL_ADD;
  Slot r2 = {VLS_SCR, 2112};
  Slot kc = {VLS_SCR, 2368};
  Slot k_r = {VLS_SCR, 2432};
  Slot t = {VLS_SCR, 2496};
  Slot buf = {VLS_SCR, 2560};
  Slot rhs = {VLS_RH, 0};
  unsigned k;
  int ok = i64_locals(s, 15) && vf_word(s, VLS_F, 25) && op2(s, OP_LOCAL_SET, VLS_SCR) && vf_word(s, VLS_F, 15) &&
           i64_const(s, 1) && i64_const(s, 0) && vf_word(s, VLS_F, 27) && slot_addr(s, buf) &&
           op2(s, OP_CALL, *kernel + LIG_TEST_FSCH) && op2(s, OP_LOCAL_GET, VLS_F) &&
           op2(s, OP_CALL, *kernel + LIG_TEST_LWALK) && op2(s, OP_LOCAL_SET, VLS_I) && vf_word(s, VLS_F, 28) &&
           op2(s, OP_LOCAL_SET, VLS_RH) && store_element(s, r2, fr_r_squared()) && store_element(s, kc, fr_small(0)) &&
           let_const(s, VLS_I, VLS_SCR, OP_I64_ADD, 2368) && base_of(s, VLS_I) && vf_word(s, VLS_F, 14) &&
           memarg(s, OP_I64_STORE, 0) && call3(s, mul, k_r, kc, r2) && vf_word(s, VLS_F, 14) && i64_const(s, 6) &&
           put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_TEE, VLS_KB) && vf_word(s, VLS_F, 19) &&
           put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, VLS_Q1) && op2(s, OP_LOCAL_GET, VLS_KB) &&
           put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VLS_I) &&
           call3(s, kadd, t, element(VLS_Q1, 0), element(VLS_I, 0)) && call3(s, mul, t, t, k_r) &&
           call3(s, *kernel + LIG_TEST_SUB, t, t, rhs) && let_const(s, VLS_I, VLS_SCR, OP_I64_ADD, 2496);
  for (k = 0; k < FR_LIMBS && ok; k++)
    ok = base_of(s, VLS_I) && memarg(s, OP_I64_LOAD, k) && (k == 0 || put_byte(s, OP_I64_OR));
  return ok && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         i64_const(s, 10) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) && vf_word(s, VLS_F, 13) &&
         op2(s, OP_LOCAL_TEE, VLS_ROWS) && i64_const(s, 4) && put_byte(s, OP_I64_ADD) && i64_const(s, 6) &&
         put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, VLS_STEP) && vf_word(s, VLS_F, 22) &&
         i64_const(s, 309 * 64) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VLS_END) &&
         let_const(s, VLS_R, VLS_ROWS, OP_I64_ADD, 1) && vp_start(s, VLS_R) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, VLS_ACC) && op2(s, OP_LOCAL_GET, VLS_COL) && i64_const(s, 64) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && vp_next(s) && vf_word(s, VLS_F, 25) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_ROOTS) && vf_word(s, VLS_F, 24) && vf_word(s, VLS_F, 10) &&
         i64_const(s, 6) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, VLS_BEND) &&
         vf_word(s, VLS_F, 9) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, VLS_LB) &&
         vf_word(s, VLS_F, 23) && op2(s, OP_LOCAL_SET, VLS_LROW) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, VLS_R) &&
         op2(s, OP_LOCAL_GET, VLS_ROWS) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && loop_head(s) && vf_word(s, VLS_F, 24) && op2(s, OP_LOCAL_SET, VLS_I) &&
         loop_head(s) && base_of(s, VLS_I) && i64_const(s, 0) && memarg(s, OP_I64_STORE, 0) &&
         let_const(s, VLS_I, VLS_I, OP_I64_ADD, 8) && while_local(s, VLS_I, OP_I64_LT_U, VLS_BEND) &&
         vf_word(s, VLS_F, 24) && op2(s, OP_LOCAL_GET, VLS_LROW) && op2(s, OP_LOCAL_GET, VLS_LB) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_BCOPY) && vf_word(s, VLS_F, 24) && vf_word(s, VLS_F, 8) &&
         vf_word(s, VLS_F, 25) && op2(s, OP_CALL, *kernel + LIG_TEST_INTT) && vf_word(s, VLS_F, 24) &&
         vf_word(s, VLS_F, 8) && i64_const(s, 2) && put_byte(s, OP_I64_ADD) && vf_word(s, VLS_F, 25) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_COSET_NTT) && vf_word(s, VLS_F, 17) && op2(s, OP_LOCAL_SET, VLS_IDX) &&
         vp_start(s, VLS_R) && loop_head(s) && base_of(s, VLS_IDX) && memarg(s, OP_I64_LOAD, 0) &&
         i64_const(s, 6) && put_byte(s, OP_I64_SHL) && vf_word(s, VLS_F, 24) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, VLS_I) && call3(s, mul, t, element(VLS_I, 0), r2) &&
         call3(s, mul, t, t, element(VLS_COL, 0)) && call3(s, kadd, element(VLS_ACC, 0), element(VLS_ACC, 0), t) &&
         let_const(s, VLS_IDX, VLS_IDX, OP_I64_ADD, 8) && vp_next(s) &&
         let_local(s, VLS_LROW, VLS_LROW, OP_I64_ADD, VLS_LB) && let_const(s, VLS_R, VLS_R, OP_I64_ADD, 1) &&
         while_local(s, VLS_R, OP_I64_LT_U, VLS_ROWS) && put_byte(s, OP_END) && i64_const(s, 0) &&
         i64_const(s, 11) && op2(s, OP_LOCAL_GET, VLS_Q1) && vf_word(s, VLS_F, 14) && i64_const(s, 1) &&
         put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, VLS_F) && op2(s, OP_CALL, *kernel + LIG_TEST_AGREE) &&
         put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_SELECT) && put_byte(s, OP_END);
}

/* The entry "vlsum", D278: the words of vh_frame; vhead, veta and vlsum (a
   code that is not 0 stops) -> the block [1, code] at h. */
static int part_lig_vlsum_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return vh_frame(s, kernel) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VHEAD) &&
         op2(s, OP_LOCAL_TEE, 4) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VETA) && op2(s, OP_LOCAL_TEE, 4) &&
         put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 3) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VLSUM) && op2(s, OP_LOCAL_SET, 4) && put_byte(s, OP_END) &&
         put_byte(s, OP_END) && base_of(s, 1) && op2(s, OP_LOCAL_GET, 4) && memarg(s, OP_I64_STORE, 1) &&
         base_of(s, 1) && i64_const(s, 1) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_END);
}

/* verify (F) -> code, D274 step 4a, D278, D292 (verify_run of lig.c 905 to
   907): vhead (0, 7, 8), veta, vprox (0, 9), vlsum (0, 10, 11) and vquad (0,
   12, 13) in that order; the first code that is not 0 stops the walk and is
   the result; else 0. Local 1 keeps the code. */
static int part_lig_verify(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return i64_locals(s, 1) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_CALL, *kernel + LIG_TEST_VHEAD) &&
         op2(s, OP_LOCAL_TEE, 1) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 0) && op2(s, OP_CALL, *kernel + LIG_TEST_VETA) && op2(s, OP_LOCAL_TEE, 1) &&
         put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VPROX) && op2(s, OP_LOCAL_TEE, 1) && put_byte(s, OP_I64_EQZ) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VLSUM) && op2(s, OP_LOCAL_TEE, 1) && put_byte(s, OP_I64_EQZ) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 0) &&
         op2(s, OP_CALL, *kernel + LIG_TEST_VQUAD) && op2(s, OP_LOCAL_SET, 1) && put_byte(s, OP_END) &&
         put_byte(s, OP_END) && put_byte(s, OP_END) && put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_END);
}

/* The entry "verify", D278, D292: the words of vh_frame; verify -> the block
   [1, code] at h. */
static int part_lig_verify_entry(Sink *s, const void *arg) {
  const uint32_t *kernel = arg;
  return vh_frame(s, kernel) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_CALL, *kernel + LIG_TEST_VERIFY) &&
         op2(s, OP_LOCAL_SET, 4) && base_of(s, 1) && op2(s, OP_LOCAL_GET, 4) && memarg(s, OP_I64_STORE, 1) &&
         base_of(s, 1) && i64_const(s, 1) && memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_END);
}

/* The 10 types of the lig block (D314): the node module writes them at type
   base 8, after kernel_types. */
enum { LIG_TYPES = 10 };

static int lig_types(Sink *s) {
  return func_type(s, 10, 0) && func_type(s, 3, 0) && func_type(s, 1, 1) && func_type(s, 1, 0) && func_type(s, 4, 0) &&
         func_type(s, 8, 1) && func_type(s, 9, 0) && func_type(s, 5, 0) && func_type(s, 5, 1) && func_type(s, 3, 1);
}

static int part_lig_test_types(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, LIG_TYPES) && lig_types(s);
}

/* The lig block takes its bases by the arg (D314): part_lig_test_functions the
   type base (0 here, 8 in the node module), part_lig_test_code the function
   base (0 here, L in the node module). lig_functions and lig_code write no
   count (the kernel_functions and kernel_code form): the node module writes
   one count for the kernel block and the lig block (D316). */
static int lig_functions(Sink *s, uint32_t base) {
  size_t i;
  int ok = 1;
  for (i = 0; i < sizeof lig_test_types && ok; i++) ok = put_uleb(s, base + lig_test_types[i]);
  return ok;
}

static int part_lig_test_functions(Sink *s, const void *arg) {
  const uint32_t *base = arg;
  return put_uleb(s, sizeof lig_test_types) && lig_functions(s, *base);
}

static int part_lig_test_exports(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 18) && put_name(s, "frsub") && put_byte(s, 0) && put_uleb(s, LIG_TEST_FRSUB) &&
         put_name(s, "frinv") && put_byte(s, 0) && put_uleb(s, LIG_TEST_FRINV) && put_name(s, "frroot") &&
         put_byte(s, 0) && put_uleb(s, LIG_TEST_FRROOT) && put_name(s, "frntt") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_FRNTT) && put_name(s, "mleaf") && put_byte(s, 0) && put_uleb(s, LIG_TEST_MLEAF) &&
         put_name(s, "mnode") && put_byte(s, 0) && put_uleb(s, LIG_TEST_MNODE) && put_name(s, "mcheck") &&
         put_byte(s, 0) && put_uleb(s, LIG_TEST_MCHECK) && put_name(s, "fsroot") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_FSROOT_ENTRY) && put_name(s, "fscols") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_FSCOLS_ENTRY) && put_name(s, "fsch") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_FSCH_ENTRY) && put_name(s, "parse") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_PARSE_ENTRY) && put_name(s, "vhead") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_VHEAD_ENTRY) && put_name(s, "frpow") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_FRPOW_ENTRY) && put_name(s, "vprox") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_VPROX_ENTRY) && put_name(s, "vquad") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_VQUAD_ENTRY) && put_name(s, "vlsum") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_VLSUM_ENTRY) && put_name(s, "verify") && put_byte(s, 0) &&
         put_uleb(s, LIG_TEST_VERIFY_ENTRY) && put_name(s, "memory") && put_byte(s, 2) && put_uleb(s, 0);
}

static int lig_code(Sink *s, const uint32_t *kernel) {
  static const Part parts[LIG_TEST_FUNCS] = {part_reduce,       part_mul,           part_add,
                                             part_fr_sub,       part_fr_inv,        part_fr_roots,
                                             part_fr_scale,     part_fr_ntt,        part_fr_intt,
                                             part_fr_coset_ntt, part_fr_coset_intt, part_lig_frsub,
                                             part_lig_frinv,    part_lig_frroot,    part_lig_frntt,
                                             part_sha512,       part_lig_bcopy,     part_lig_leaf,
                                             part_lig_node,     part_lig_check,     part_lig_mleaf,
                                             part_lig_mnode,    part_lig_mcheck,    part_lig_fsdig,
                                             part_lig_fsroot,   part_lig_fsroot_entry, part_lig_fscols,
                                             part_lig_fsidx,    part_lig_fscols_entry, part_lig_fsch,
                                             part_lig_fsch_entry, part_lig_parse, part_lig_parse_entry,
                                             part_lig_frload, part_lig_vhead, part_lig_vhead_entry,
                                             part_lig_frpow, part_lig_veta, part_lig_agree, part_lig_vprox,
                                             part_lig_frpow_entry, part_lig_vprox_entry,
                                             part_lig_vquad, part_lig_vquad_entry,
                                             part_lig_lwalk, part_lig_vlsum, part_lig_vlsum_entry,
                                             part_lig_verify, part_lig_verify_entry};
  size_t i;
  int ok = 1;
  for (i = 0; i < LIG_TEST_FUNCS && ok; i++) ok = sized(s, parts[i], kernel);
  return ok;
}

static int part_lig_test_code(Sink *s, const void *arg) {
  return put_uleb(s, LIG_TEST_FUNCS) && lig_code(s, arg);
}

int wasm_write_lig_test(FILE *out, FILE *err) {
  static const uint32_t zero = 0;
  Sink s = {out, 0, err, 0, 0};
  size_t i;
  int ok = 1;
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_lig_test_types, NULL) &&
       section(&s, SECTION_FUNCTION, part_lig_test_functions, &zero) &&
       section(&s, SECTION_MEMORY, part_memory, NULL) && section(&s, SECTION_EXPORT, part_lig_test_exports, NULL) &&
       section(&s, SECTION_CODE, part_lig_test_code, &zero);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm lig kernel module\n", err);
  return ok;
}

/* The node module (S8 U4, D311 step 2, D314). The types are kernel_types
   (KERNEL_TYPES) then lig_types at type base KERNEL_TYPES. The functions are
   the IR kernel block at K = NODE_KERNEL (Poseidon2, SHA-512, Ed25519 with
   verify), then the lig block at L = K + KERNEL_FUNCS (with 4 duplicates:
   reduce, mul, add and sha512). The node functions come after
   L + LIG_TEST_FUNCS (steps 3 and 4, below). The lig entries are not
   exported: the module exports `memory` and the 6 node functions. */
enum { NODE_KERNEL = 0, NODE_LIG = NODE_KERNEL + KERNEL_FUNCS, NODE_FUNCS = NODE_LIG + LIG_TEST_FUNCS };

/* The node functions (S8 U4, D311 step 3, D312): node_hash, node_step and
   the 2 stream test entries chainZero and chainStep, at NODE_FUNCS; their 3
   types at NODE_TYPES. A record of node_step is the 21 words of chainStep
   (D317): i, prev (4), opD (4), piD (4), sig (8). node_hash uses
   32 + HASH_BYTES + 64 bytes at OUT: the digest (4 words), then the kernel
   scratch, then the digest limbs; the node functions use no fixed address. */
enum {
  NODE_HASH = NODE_FUNCS,
  NODE_STEP,
  NODE_CHAIN_ZERO,
  NODE_CHAIN_STEP,
  NODE_CHECK,
  NODE_CHAIN_CHECK,
  NODE_FRAME,
  NODE_CHECK_KEY,
  NODE_ALL
};
enum { NODE_TYPES = KERNEL_TYPES + LIG_TYPES, NODE_STEP_WORDS = 1 + 3 * FR_WORDS + 8 };

/* S8 U5 5c1 (S8-NOTES D350): KEY_BASE_G, the mutable i32 global of the
   server key base (init WASM_TFHE_KSK). The KSK words start at the base and
   the BSK words at the base + 8 TFHE_KSK_WORDS (= TFHE_BSK - TFHE_KSK).
   Global 0 is the i64 heap word, as in the node module. 5c2a (D360): the
   enum is here, above the node functions: the wrapper node_check sets it. */
enum { KEY_BASE_G = 1, NODE_REGISTRY_G = 2 };
/* The refusal codes of node_check after the lig codes 0 .. 13 (Q-S8-13,
   Q-S8-15): LINK = the index word or the prev words of an entry, FROST = its
   signature, BIND = its piD words (or an empty proof), OP = its opD words or
   a segment of T that does not fit (step 5b, Q-S8-24, D342); FHE = the
   settle check of stage 3 after the last entry (S8 U5 k3d, Q-S8-36). */
enum {
  NODE_ERR_LINK = 14,
  NODE_ERR_FROST = 15,
  NODE_ERR_BIND = 16,
  NODE_ERR_OP = 17,
  NODE_ERR_HEAP = 18,
  NODE_ERR_FHE = 19,
  NODE_ERR_CIRCUIT = 20
};

/* S8 U5 k3c (Q-S8-34, Q-S8-35): the node heap ends at NODE_HEAP_END =
   TFHE_BASE (the TFHE tables, then the KSK at WASM_TFHE_KSK). The memory
   minimum is TFHE_PAGES, so grow_to never grows the node memory: node_check
   and node_frame refuse an end above NODE_HEAP_END with NODE_ERR_HEAP (the
   comments of node_check and node_frame). */
enum { NODE_HEAP_END = 0x400000 };
/* The Poseidon2 tags of the digest of the proof words of an entry (D323) and
   of its opD input (step 5b, D342); the entry count of T and the first public
   word of a frame (test/nodetr.h: NODE_STAGES, NODE_PUB_AT). */
enum { NODE_TAG_PROOF = 15, NODE_TAG_OP = 17 };
enum { NODE_ENTRIES = 5, NODE_PUB_WORD = 10 };
/* The out block of node_check (step 4b, D323), each offset from the sizes:
   word 0 = the index; D = the node_hash block of h; T = the node_hash block
   of the proof digest; V = the scratch of the Ed25519 verify (its hash input
   R, A, M is at VER_HBUF: 64 bytes and the 104 bytes of the 13 signed
   words); F = the words of node_frame (256 bytes); SCR = the lig scratch,
   with an open end. */
enum {
  NODE_AT_D = 8,
  NODE_AT_T = NODE_AT_D + 32 + HASH_BYTES + 64,
  NODE_AT_V = NODE_AT_T + 32 + HASH_BYTES + 64,
  NODE_AT_F = NODE_AT_V + VER_HBUF + 64 + 8 * (NODE_STEP_WORDS - 8),
  NODE_AT_SCR = NODE_AT_F + 256
};

/* node_hash: (tag, words, n, out) -> 0; the Poseidon2 digest of the n words
   at WORDS with TAG (poseidon2_hash), 4 words at OUT. Local 4 = out + 32 is
   the kernel scratch; the digest limbs are at local 4 + HASH_BYTES. */
static int part_node_hash(Sink *s, const void *arg) {
  Slot limbs = {4, HASH_BYTES};
  unsigned w;
  int ok = i64_locals(s, 1) && op2(s, OP_LOCAL_GET, 3) && i64_const(s, 8 * FR_WORDS) && put_byte(s, OP_I64_ADD) &&
           op2(s, OP_LOCAL_SET, 4) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, 2) &&
           slot_addr(s, limbs) && op2(s, OP_LOCAL_GET, 4) && op2(s, OP_CALL, NODE_KERNEL + KERNEL_HASH);
  (void)arg;
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = base_of(s, 3) && join(s, 4, HASH_BYTES / 8u + 2u * w) && memarg(s, OP_I64_STORE, w);
  return ok && i64_const(s, 0) && put_byte(s, OP_END);
}

/* node_step: (entry, out) -> 0; h_i of the record at ENTRY, hashed in place
   with tag 1 (chainStep, D317); OUT as for node_hash. */
static int part_node_step(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 0) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, 0) && i64_const(s, NODE_STEP_WORDS) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_CALL, NODE_HASH) && put_byte(s, OP_END);
}

/* Ends a chain entry: stores the block count FR_WORDS plus the 0 of the call
   at h, then returns h. */
static int node_block_end(Sink *s) {
  return i64_const(s, FR_WORDS) && put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* chainZero: [x] -> the block [4, node_hash(1, none, 0)] at h = 8n. */
static int part_node_chain_zero(Sink *s, const void *arg) {
  Slot out = {1, 8};
  (void)arg;
  return i64_locals(s, 1) && heap_local(s) && base_of(s, 1) && i64_const(s, 1) && i64_const(s, 0) &&
         i64_const(s, 0) && slot_addr(s, out) && op2(s, OP_CALL, NODE_HASH) && node_block_end(s);
}

/* chainStep: [i, prev, opD, piD, sig] (21 words, else a trap) -> the block
   [4, node_step of the input] at h = 168. */
static int part_node_chain_step(Sink *s, const void *arg) {
  Slot out = {1, 8};
  (void)arg;
  return i64_locals(s, 1) && count_guard(s, NODE_STEP_WORDS) && heap_local(s) && base_of(s, 1) &&
         i64_const(s, 0) && slot_addr(s, out) && op2(s, OP_CALL, NODE_STEP) && node_block_end(s);
}

/* The link check of one word (Q-S8-13, code 14): word 1 + W of the entry at
   local 6 (prev) against word W of the digest at local 7 (h of the entry
   before). A difference stores the 1-based index of the entry at OUT and
   returns NODE_ERR_LINK. */
static int node_link_word(Sink *s, uint32_t w) {
  return base_of(s, 6) && memarg(s, OP_I64_LOAD, 1u + w) && base_of(s, 7) && memarg(s, OP_I64_LOAD, w) &&
         put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && base_of(s, 4) &&
         op2(s, OP_LOCAL_GET, 5) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0) &&
         i64_const(s, NODE_ERR_LINK) && put_byte(s, OP_RETURN) && put_byte(s, OP_END);
}

/* The start of a refusal of node_check (step 4b, D323): under the condition
   on the stack, word 0 at OUT := the 1-based index of the entry. The caller
   pushes the code, then OP_RETURN and OP_END. */
static int node_refuse(Sink *s) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && base_of(s, 4) && op2(s, OP_LOCAL_GET, 5) && i64_const(s, 1) &&
         put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0);
}

/* node_frame: (n, p, scr, f) -> 0 or NODE_ERR_HEAP (step 4b, D323; k3c); vh_frame with a base: the
   N words of a U3 verify entry (the comment of vhead) are at P, not at 0. It
   fills F (29 words) for LIG_TEST_VERIFY with the lig scratch from SCR, and
   it grows the memory to the end of that scratch (an end above NODE_HEAP_END
   gives NODE_ERR_HEAP before the scratch writes). N is not read: node_check
   checks the fit of the frame first (step 5b, D342). Local 4 = a temp.
   nf_word pushes word W at P times F; nf_set stores word I at P in word W of
   the block F. */
static int nf_word(Sink *s, uint32_t w, uint64_t f) {
  return base_of(s, 1) && memarg(s, OP_I64_LOAD, w) && (f == 1u || (i64_const(s, f) && put_byte(s, OP_I64_MUL)));
}

static int nf_set(Sink *s, uint32_t i, uint32_t w) {
  return base_of(s, 3) && nf_word(s, i, 1) && memarg(s, OP_I64_STORE, w);
}

static int part_node_frame(Sink *s, const void *arg) {
  (void)arg;
  return i64_locals(s, 1) && grow_to(s, 2) && nf_set(s, 0, 1) &&
         nf_set(s, 1, 8) && nf_set(s, 3, 9) && nf_set(s, 4, 10) && nf_set(s, 5, 11) && nf_set(s, 6, 12) &&
         nf_set(s, 2, 13) && nf_set(s, 7, 5) && nf_set(s, 8, 7) && nf_set(s, 9, 3) && base_of(s, 3) &&
         i64_const(s, 1) && nf_word(s, 1, 1) && put_byte(s, OP_I64_SHL) && memarg(s, OP_I64_STORE, 14) &&
         base_of(s, 3) && nf_word(s, 7, 32) && nf_word(s, 8, 32) && put_byte(s, OP_I64_ADD) && i64_const(s, 80) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 4) &&
         memarg(s, OP_I64_STORE, 2) && base_of(s, 3) && op2(s, OP_LOCAL_GET, 4) && nf_word(s, 9, 8) &&
         put_byte(s, OP_I64_ADD) && memarg(s, OP_I64_STORE, 0) && vh_at(s, 4) && nf_word(s, 7, 64) && vh_end(s) &&
         vh_at(s, 6) && nf_word(s, 8, 64) && vh_end(s) && vh_cell(s, 15, 64) && vh_cell(s, 16, 64) &&
         vh_cell(s, 17, 2472) && vh_cell(s, 18, 9888) && vh_at(s, 19) && vf_word(s, 3, 14) && i64_const(s, 320) &&
         put_byte(s, OP_I64_MUL) && vh_end(s) && vh_at(s, 20) && nf_word(s, 2, 1) && i64_const(s, 4) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 309 * 64) && put_byte(s, OP_I64_MUL) && vh_end(s) &&
         vh_cell(s, 21, 309 * 64) && vh_cell(s, 22, 309 * 64) && vh_at(s, 23) && nf_word(s, 2, 1) && nf_word(s, 3, 1) &&
         put_byte(s, OP_I64_MUL) && i64_const(s, 6) && put_byte(s, OP_I64_SHL) && vh_end(s) && vh_at(s, 24) &&
         nf_word(s, 4, 64) && vh_end(s) && vh_at(s, 25) && nf_word(s, 9, 4) && nf_word(s, 7, 32) &&
         put_byte(s, OP_I64_ADD) && nf_word(s, 8, 32) && put_byte(s, OP_I64_ADD) && nf_word(s, 2, 32) &&
         put_byte(s, OP_I64_ADD) && vf_word(s, 3, 14) && i64_const(s, 160) && put_byte(s, OP_I64_MUL) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 14336) && put_byte(s, OP_I64_ADD) && vh_end(s) && vh_cell(s, 26, 40) &&
         vh_cell(s, 27, 64) && vh_cell(s, 28, 64) && op2(s, OP_LOCAL_GET, 2) && i64_const(s, NODE_HEAP_END) &&
         put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, NODE_ERR_HEAP) &&
         put_byte(s, OP_RETURN) && put_byte(s, OP_END) && grow_to(s, 2) && i64_const(s, 80) &&
         op2(s, OP_LOCAL_GET, 1) &&
         put_byte(s, OP_I64_ADD) && nf_word(s, 7, 1) && vf_word(s, 3, 4) &&
         op2(s, OP_CALL, NODE_LIG + LIG_TEST_FRLOAD) && nf_word(s, 7, 32) && i64_const(s, 80) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_ADD) && nf_word(s, 8, 1) &&
         vf_word(s, 3, 6) && op2(s, OP_CALL, NODE_LIG + LIG_TEST_FRLOAD) && i64_const(s, 0) && put_byte(s, OP_END);
}

/* The binding of node_check (step 4b, D323): word W of the piD field of the
   entry at local 6 against word W of the proof digest at local 11. A
   difference stores the 1-based index of the entry at OUT and returns
   NODE_ERR_BIND. */
static int node_bind_word(Sink *s, uint32_t w) {
  return base_of(s, 6) && memarg(s, OP_I64_LOAD, 1u + 2u * FR_WORDS + w) && base_of(s, 11) &&
         memarg(s, OP_I64_LOAD, w) && put_byte(s, OP_I64_NE) && node_refuse(s) && i64_const(s, NODE_ERR_BIND) &&
         put_byte(s, OP_RETURN) && put_byte(s, OP_END);
}

/* The refusal of a check of node_check: an if on the condition; it stores
   the 1-based index i + 1 at OUT and returns CODE (step 5b, D342). */
static int node_refuse_code(Sink *s, uint64_t code) {
  return node_refuse(s) && i64_const(s, code) && put_byte(s, OP_RETURN) && put_byte(s, OP_END);
}

/* The opD bind of node_check (step 5b, D342): word W of the opD field of the
   entry at local 6 against word W of the digest at local 11 (NODE_ERR_OP). */
static int node_opd_word(Sink *s, uint32_t w) {
  return base_of(s, 6) && memarg(s, OP_I64_LOAD, 1u + FR_WORDS + w) && base_of(s, 11) &&
         memarg(s, OP_I64_LOAD, w) && put_byte(s, OP_I64_NE) && node_refuse_code(s, NODE_ERR_OP);
}

/* Pushes the count of the words from (local A) + B to the end z (local 12)
   of the words; the caller makes sure that (local A) + B is at most z. */
static int node_room(Sink *s, uint32_t a, uint64_t b) {
  return op2(s, OP_LOCAL_GET, 12) && op2(s, OP_LOCAL_GET, a) && put_byte(s, OP_I64_SUB) && i64_const(s, b) &&
         put_byte(s, OP_I64_SUB) && i64_const(s, 3) && put_byte(s, OP_I64_SHR_U);
}

/* Pushes word J of the frame of the entry segment at p (local 8), times F;
   the frame starts after the length word. */
static int nc_word(Sink *s, uint32_t j, uint64_t f) {
  return base_of(s, 8) && memarg(s, OP_I64_LOAD, j + 1u) && (f == 1u || (i64_const(s, f) && put_byte(s, OP_I64_MUL)));
}

/* Copies local C words from the address at local A to the address at local
   Q (the opD input, step 5b, D342 g6); Q and A move on, C ends at 0. */
static int node_copy(Sink *s, uint32_t q, uint32_t a, uint32_t c) {
  return put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, c) && put_byte(s, OP_I64_EQZ) &&
         op2(s, OP_BR_IF, 0) && loop_head(s) && base_of(s, q) && base_of(s, a) && memarg(s, OP_I64_LOAD, 0) &&
         memarg(s, OP_I64_STORE, 0) && let_const(s, q, q, OP_I64_ADD, 8) && let_const(s, a, a, OP_I64_ADD, 8) &&
         let_const(s, c, c, OP_I64_SUB, 1) && op2(s, OP_LOCAL_GET, c) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
         op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* S8 U5 k3d (Q-S8-36, Q-S8-37): the stage of the settle check of
   node_check (the D334 map: stage 3 = FHE_SETTLE, its block input = the
   first TFHE_BLOCK_WORDS words of r_1, its outputs = r_3). */
enum { NODE_FHE_STAGE = 3 };

/* At entry I + 1 (local 5 = I): local L := k + 16 (the address of r, k =
   local 15) and local L + 1 := m (local 16). */
static int node_fhe_save_at(Sink *s, uint64_t i, uint32_t l) {
  return op2(s, OP_LOCAL_GET, 5) && i64_const(s, i) && put_byte(s, OP_I64_EQ) && put_byte(s, OP_IF) &&
         put_byte(s, TYPE_EMPTY) && let_const(s, l, 15, OP_I64_ADD, 16) && op2(s, OP_LOCAL_GET, 16) &&
         op2(s, OP_LOCAL_SET, l + 1u) && put_byte(s, OP_END);
}

/* The sources of the settle check: locals 21 = r_1, 22 = m_1 (entry 1) and
   23 = r_3, 24 = m_3 (entry 3). */
static int node_fhe_save(Sink *s) {
  return node_fhe_save_at(s, 0, 21) && node_fhe_save_at(s, NODE_FHE_STAGE - 1u, 23);
}

/* A refusal of the settle check: an if on the condition; it stores the
   index NODE_FHE_STAGE at OUT and returns CODE (the digest stays h_n). */
static int node_fhe_refuse(Sink *s, uint64_t code) {
  return put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && base_of(s, 4) && i64_const(s, NODE_FHE_STAGE) &&
         memarg(s, OP_I64_STORE, 0) && i64_const(s, code) && put_byte(s, OP_RETURN) && put_byte(s, OP_END);
}

/* Below the TFHE function enum (it uses TFHE_ENTRY_SETTLE). */
static int node_fhe_settle(Sink *s);

/* Locate the trusted host registry slot and check the proof geometry
   before NODE_FRAME uses it. Keep the slot address in local 18. */
static int node_circuit_slot(Sink *s) {
  enum { kinds = FHE_AMD - FHE_THETA + 1, bytes = WASM_NODE_REGISTRY_BYTES };
  unsigned w;
  int ok = base_of(s, 15) && memarg(s, OP_I64_LOAD, 0) && i64_const(s, FHE_THETA) &&
           put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_TEE, 17) && i64_const(s, kinds) &&
           put_byte(s, OP_I64_GE_U) && node_refuse_code(s, NODE_ERR_CIRCUIT) &&
           op2(s, OP_GLOBAL_GET, NODE_REGISTRY_G) && op2(s, OP_LOCAL_TEE, 18) &&
           i64_const(s, WASM_NODE_REGISTRY) && put_byte(s, OP_I64_LT_U) &&
           op2(s, OP_LOCAL_GET, 18) && i64_const(s, WASM_TFHE_KSK - kinds * bytes) &&
           put_byte(s, OP_I64_GT_U) && put_byte(s, OP_I32_OR) && node_refuse_code(s, NODE_ERR_CIRCUIT) &&
           op2(s, OP_LOCAL_GET, 18) && op2(s, OP_LOCAL_GET, 17) && i64_const(s, bytes) &&
           put_byte(s, OP_I64_MUL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 18);
  for (w = 0; w < 8 && ok; w++)
    ok = nc_word(s, w + 1, 1) && vf_word(s, 18, w) && put_byte(s, OP_I64_NE) &&
         node_refuse_code(s, NODE_ERR_CIRCUIT);
  return ok;
}

/* The digest encodes each circuit word in four bytes. Enforce that
   representation before hashing the code that Ligero will execute. */
static int node_circuit_pin(Sink *s) {
  unsigned w;
  int ok = vf_word(s, 9, 2) && op2(s, OP_LOCAL_SET, 17) &&
           vf_word(s, 9, 3) && i64_const(s, 8) && put_byte(s, OP_I64_MUL) &&
           op2(s, OP_LOCAL_GET, 17) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 10) &&
           loop_head(s) && vf_word(s, 17, 0) && i64_const(s, UINT32_MAX) && put_byte(s, OP_I64_GT_U) &&
           node_refuse_code(s, NODE_ERR_CIRCUIT) && let_const(s, 17, 17, OP_I64_ADD, 8) &&
           while_local(s, 17, OP_I64_LT_U, 10) &&
           vf_word(s, 9, 2) && vf_word(s, 9, 3) && vf_word(s, 9, 16) && vf_word(s, 9, 25) &&
           op2(s, OP_CALL, NODE_LIG + LIG_TEST_FSDIG) && vf_word(s, 9, 16) && op2(s, OP_LOCAL_SET, 10);
  for (w = 0; w < 8 && ok; w++)
    ok = vf_word(s, 10, w) && vf_word(s, 18, w + 8) && put_byte(s, OP_I64_NE) &&
         node_refuse_code(s, NODE_ERR_CIRCUIT);
  return ok;
}

/* node_check: (vk, transcript, n, proofs, out) -> code (Q-S8-14, Q-S8-15;
   step 5b: Q-S8-24, Q-S8-25, D342); the fold driver of the chain (step 4a,
   D320) with the checks of step 4b (D323) and of step 5b. OUT word 0 holds
   z, the end of the words (a byte address), at the call. PROOFS = the head
   segment (m_0, then the m_0 words of r_0), then for each entry a segment:
   len, the len frame words, kind, m, the m words of r. Locals: i 5 (the
   entries done), e 6 (the address of the entry), d 7 = out + NODE_AT_D (the
   node_hash block; the digest h is its first 4 words), p 8 (the segment of
   the entry), f 9 = out + NODE_AT_F, c 10 (a code or a count), t 11 = out +
   NODE_AT_T, z 12, l 13 (len), w 14 (the proof words), k 15 (the address of
   kind), m 16, q 17 and a 18 (copy addresses), x 19 (the opD word count), u
   20 (the public words 4 w7 + 4 w8 of the frame). h_0 = node_hash(1, none,
   0). n other than NODE_ENTRIES or a head segment that does not fit gives
   NODE_ERR_OP with index 1. For each entry, in this order (Q-S8-25: the old
   checks keep their order): the index word against i + 1 and the link
   (NODE_ERR_LINK); len in the words (NODE_ERR_OP); w = w0 / 8 rounded up,
   0 or not below len (NODE_ERR_BIND); the frame fit: len at least 10 and
   the sum of the frame parts (NODE_ERR_OP); the digest of the last w frame
   words (NODE_TAG_PROOF) against piD (NODE_ERR_BIND); the op segment in the
   words (NODE_ERR_OP); opD = node_hash(NODE_TAG_OP, [kind, u, m, the u words
   from frame word 10, r, and for entry 1 with m_0 > 0: m_0, r_0]) of a copy
   at out + NODE_AT_SCR against the opD words (NODE_ERR_OP); node_frame (it
   fills F and the lig scratch, so it comes after the opD copy);
   LIG_TEST_VERIFY (its code 7 .. 13 goes out unchanged); the Ed25519 verify
   of the 8 signature words under VK on the 13 words before them
   (NODE_ERR_FROST); then h_i = node_step(e, d) and e := e + 168. Words after
   the last segment give NODE_ERR_OP with index n and h_n. Word 0 at OUT =
   the 1-based index of the refused entry, 0 when all entries pass; the
   digest at out + 8 is then h_n, and on a refusal of an entry check it is h
   of the entry before. OUT needs NODE_AT_SCR bytes and the scratch after
   them, all below NODE_HEAP_END (S8 U5 k3c, Q-S8-34): OUT above
   NODE_HEAP_END - NODE_AT_SCR gives NODE_ERR_HEAP before any write (OUT is
   not written); z above OUT, or the transcript end t + 168 NODE_ENTRIES
   above OUT, gives NODE_ERR_HEAP with index 1; an end of the opD copy or of
   the frame scratch (node_frame) above NODE_HEAP_END gives NODE_ERR_HEAP
   with the index of the entry. After the last entry (S8 U5 k3d, Q-S8-36,
   Q-S8-37): the settle check of stage 3 (node_fhe_settle; locals 21 .. 24
   = r_1, m_1, r_3, m_3 from entries 1 and 3) gives NODE_ERR_FHE or
   NODE_ERR_HEAP with index 3. */
static int part_node_check(Sink *s, const void *arg) {
  unsigned w;
  int ok = i64_locals(s, 20) && op2(s, OP_LOCAL_GET, 4) && i64_const(s, NODE_HEAP_END - NODE_AT_SCR) &&
           put_byte(s, OP_I64_GT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
           i64_const(s, NODE_ERR_HEAP) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) && base_of(s, 4) &&
           memarg(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_SET, 12) &&
           op2(s, OP_LOCAL_GET, 4) && i64_const(s, NODE_AT_D) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 7) &&
           i64_const(s, 1) && i64_const(s, 0) && i64_const(s, 0) && op2(s, OP_LOCAL_GET, 7) &&
           op2(s, OP_CALL, NODE_HASH) && op2(s, OP_LOCAL_SET, 5) && let_const(s, 9, 4, OP_I64_ADD, NODE_AT_F) &&
           let_const(s, 11, 4, OP_I64_ADD, NODE_AT_T);
  (void)arg;
  ok = ok && op2(s, OP_LOCAL_GET, 12) && op2(s, OP_LOCAL_GET, 4) && put_byte(s, OP_I64_GT_U) &&
       node_refuse_code(s, NODE_ERR_HEAP) && op2(s, OP_LOCAL_GET, 1) &&
       i64_const(s, 8 * NODE_STEP_WORDS * NODE_ENTRIES) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 4) &&
       put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_HEAP);
  ok = ok && op2(s, OP_LOCAL_GET, 2) && i64_const(s, NODE_ENTRIES) && put_byte(s, OP_I64_NE) &&
       node_refuse_code(s, NODE_ERR_OP) && op2(s, OP_LOCAL_GET, 3) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, 12) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) && base_of(s, 3) &&
       memarg(s, OP_I64_LOAD, 0) && node_room(s, 3, 8) && put_byte(s, OP_I64_GT_U) &&
       node_refuse_code(s, NODE_ERR_OP) && op2(s, OP_LOCAL_GET, 3) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) &&
       base_of(s, 3) && memarg(s, OP_I64_LOAD, 0) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 8);
  ok = ok && op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_SET, 6) && put_byte(s, OP_BLOCK) && put_byte(s, TYPE_EMPTY) &&
       op2(s, OP_LOCAL_GET, 2) && put_byte(s, OP_I64_EQZ) && op2(s, OP_BR_IF, 0) && loop_head(s) && base_of(s, 6) &&
       memarg(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_GET, 5) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
       put_byte(s, OP_I64_NE) && node_refuse_code(s, NODE_ERR_LINK);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = node_link_word(s, w);
  ok = ok && op2(s, OP_LOCAL_GET, 8) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 12) &&
       put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) && base_of(s, 8) && memarg(s, OP_I64_LOAD, 0) &&
       op2(s, OP_LOCAL_TEE, 13) && node_room(s, 8, 8) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 0, 1) && i64_const(s, 3) && put_byte(s, OP_I64_SHR_U) && nc_word(s, 0, 1) && i64_const(s, 7) &&
       put_byte(s, OP_I64_AND) && i64_const(s, 7) && put_byte(s, OP_I64_ADD) && i64_const(s, 3) &&
       put_byte(s, OP_I64_SHR_U) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 14) && put_byte(s, OP_I64_EQZ) &&
       node_refuse_code(s, NODE_ERR_BIND) && op2(s, OP_LOCAL_GET, 14) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, 13) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_BIND) &&
       op2(s, OP_LOCAL_GET, 13) && i64_const(s, 10) && put_byte(s, OP_I64_LT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 7, 1) && op2(s, OP_LOCAL_GET, 13) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 8, 1) && op2(s, OP_LOCAL_GET, 13) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 9, 1) && op2(s, OP_LOCAL_GET, 13) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 9, 1) && i64_const(s, 5) && put_byte(s, OP_I64_LT_U) && node_refuse_code(s, NODE_ERR_OP) &&
       nc_word(s, 7, 4) && nc_word(s, 8, 4) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 20) && nc_word(s, 9, 1) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 14) && put_byte(s, OP_I64_ADD) && i64_const(s, 10) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 13) && put_byte(s, OP_I64_NE) && node_refuse_code(s, NODE_ERR_OP) &&
       i64_const(s, NODE_TAG_PROOF) && op2(s, OP_LOCAL_GET, 8) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, 13) && op2(s, OP_LOCAL_GET, 14) && put_byte(s, OP_I64_SUB) && i64_const(s, 3) &&
       put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 14) && op2(s, OP_LOCAL_GET, 11) &&
       op2(s, OP_CALL, NODE_HASH) && op2(s, OP_LOCAL_SET, 10);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = node_bind_word(s, w);
  ok = ok && op2(s, OP_LOCAL_GET, 8) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 13) &&
       i64_const(s, 3) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_TEE, 15) &&
       i64_const(s, 16) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 12) && put_byte(s, OP_I64_GT_U) &&
       node_refuse_code(s, NODE_ERR_OP) && base_of(s, 15) && memarg(s, OP_I64_LOAD, 1) && op2(s, OP_LOCAL_TEE, 16) &&
       node_room(s, 15, 16) && put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_OP) && node_fhe_save(s) &&
       op2(s, OP_LOCAL_GET, 20) && op2(s, OP_LOCAL_GET, 16) && put_byte(s, OP_I64_ADD) && i64_const(s, 3) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 19) && op2(s, OP_LOCAL_GET, 5) && put_byte(s, OP_I64_EQZ) &&
       put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && base_of(s, 3) && memarg(s, OP_I64_LOAD, 0) &&
       op2(s, OP_LOCAL_TEE, 18) && i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) &&
       put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 19) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, 18) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 19) && put_byte(s, OP_END) &&
       put_byte(s, OP_END) && let_const(s, 17, 4, OP_I64_ADD, NODE_AT_SCR) && op2(s, OP_LOCAL_GET, 19) &&
       i64_const(s, 3) && put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_GET, 17) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_SET, 18) && op2(s, OP_LOCAL_GET, 18) && i64_const(s, NODE_HEAP_END) &&
       put_byte(s, OP_I64_GT_U) && node_refuse_code(s, NODE_ERR_HEAP) && grow_to(s, 18) && base_of(s, 17) &&
       base_of(s, 15) && memarg(s, OP_I64_LOAD, 0) &&
       memarg(s, OP_I64_STORE, 0) && base_of(s, 17) && op2(s, OP_LOCAL_GET, 20) && memarg(s, OP_I64_STORE, 1) &&
       base_of(s, 17) && op2(s, OP_LOCAL_GET, 16) && memarg(s, OP_I64_STORE, 2) &&
       let_const(s, 17, 17, OP_I64_ADD, 24) && let_const(s, 18, 8, OP_I64_ADD, 8u * (1u + NODE_PUB_WORD)) &&
       op2(s, OP_LOCAL_GET, 20) && op2(s, OP_LOCAL_SET, 10) && node_copy(s, 17, 18, 10) &&
       let_const(s, 18, 15, OP_I64_ADD, 16) && op2(s, OP_LOCAL_GET, 16) && op2(s, OP_LOCAL_SET, 10) &&
       node_copy(s, 17, 18, 10) && op2(s, OP_LOCAL_GET, 5) && put_byte(s, OP_I64_EQZ) && put_byte(s, OP_IF) &&
       put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 3) && op2(s, OP_LOCAL_SET, 18) && base_of(s, 3) &&
       memarg(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_TEE, 10) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
       put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && let_const(s, 10, 10, OP_I64_ADD, 1) &&
       node_copy(s, 17, 18, 10) && put_byte(s, OP_END) && put_byte(s, OP_END) && i64_const(s, NODE_TAG_OP) &&
       op2(s, OP_LOCAL_GET, 4) && i64_const(s, NODE_AT_SCR) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 19) &&
       op2(s, OP_LOCAL_GET, 11) && op2(s, OP_CALL, NODE_HASH) && op2(s, OP_LOCAL_SET, 10);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = node_opd_word(s, w);
  ok = ok && node_circuit_slot(s) && op2(s, OP_LOCAL_GET, 13) &&
       op2(s, OP_LOCAL_GET, 8) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_LOCAL_GET, 4) && i64_const(s, NODE_AT_SCR) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 9) &&
       op2(s, OP_CALL, NODE_FRAME) && op2(s, OP_LOCAL_TEE, 10) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
       node_refuse(s) && op2(s, OP_LOCAL_GET, 10) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) &&
       node_circuit_pin(s) &&
       op2(s, OP_LOCAL_GET, 15) && i64_const(s, 16) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 16) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, 8);
  ok = ok && op2(s, OP_LOCAL_GET, 9) && op2(s, OP_CALL, NODE_LIG + LIG_TEST_VERIFY) && op2(s, OP_LOCAL_TEE, 10) &&
       i64_const(s, 0) && put_byte(s, OP_I64_NE) && node_refuse(s) && op2(s, OP_LOCAL_GET, 10) &&
       put_byte(s, OP_RETURN) && put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 6) &&
       i64_const(s, 8 * (NODE_STEP_WORDS - 8)) && op2(s, OP_LOCAL_GET, 6) && i64_const(s, 8 * (NODE_STEP_WORDS - 8)) &&
       put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_GET, 4) && i64_const(s, NODE_AT_V) && put_byte(s, OP_I64_ADD) &&
       op2(s, OP_CALL, NODE_KERNEL + KERNEL_ED + ED_VERIFY) && put_byte(s, OP_I64_EQZ) &&
       node_refuse_code(s, NODE_ERR_FROST);
  return ok && op2(s, OP_LOCAL_GET, 6) && i64_const(s, 8 * NODE_STEP_WORDS) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, 6) && op2(s, OP_LOCAL_GET, 7) && op2(s, OP_CALL, NODE_STEP) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, 6) && op2(s, OP_LOCAL_GET, 5) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_TEE, 5) && op2(s, OP_LOCAL_GET, 2) && put_byte(s, OP_I64_LT_U) && op2(s, OP_BR_IF, 0) &&
         put_byte(s, OP_END) && put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, 8) && op2(s, OP_LOCAL_GET, 12) &&
         put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && base_of(s, 4) &&
         op2(s, OP_LOCAL_GET, 5) && memarg(s, OP_I64_STORE, 0) && i64_const(s, NODE_ERR_OP) &&
         put_byte(s, OP_RETURN) && put_byte(s, OP_END) && node_fhe_settle(s) && base_of(s, 4) &&
         i64_const(s, 0) && memarg(s, OP_I64_STORE, 0) && i64_const(s, 0) && put_byte(s, OP_END);
}

/* check(N, registry): T = [n, vk (4 words), the transcript (21 n words), the head segment,
   the entry segments (the comment of node_check)] -> the block [6, code,
   index, h (4 words)] at h = 8N, N = the word count (step 5b, D342: the input
   IS T of test/nodetr.h; no trap: n other than NODE_ENTRIES and a segment
   that does not fit give NODE_ERR_OP). PROOFS = T word 5 + 21 NODE_ENTRIES.
   The out block of node_check is at h + 16: its word 0 = z = 8N at the call,
   then the index; its digest is the 4 words h. */
static int part_node_chain_check(Sink *s, const void *arg) {
  (void)arg;
  return i64_locals(s, 2) && i32_const(s, WASM_TFHE_KSK) && op2(s, OP_GLOBAL_SET, KEY_BASE_G) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_GLOBAL_SET, NODE_REGISTRY_G) &&
         op2(s, OP_LOCAL_GET, 0) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
         op2(s, OP_LOCAL_TEE, 2) && put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, 2) &&
         memarg(s, OP_I64_STORE, 2) && i64_const(s, 8) && i64_const(s, 40) && mck_word(s, 0, 1) &&
         i64_const(s, 8 * (5 + NODE_STEP_WORDS * NODE_ENTRIES)) && op2(s, OP_LOCAL_GET, 2) && i64_const(s, 16) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_CALL, NODE_CHECK) && op2(s, OP_LOCAL_SET, 3) && base_of(s, 2) &&
         op2(s, OP_LOCAL_GET, 3) && memarg(s, OP_I64_STORE, 1) && base_of(s, 2) && i64_const(s, 6) &&
         memarg(s, OP_I64_STORE, 0) && op2(s, OP_LOCAL_GET, 2) && put_byte(s, OP_END);
}

/* S8 U5 5c2a (S8-NOTES D358, D360): the export node_check, NODE_CHECK_KEY:
   (vk, ek, t, n, proofs, out, registry) -> the result of NODE_CHECK
   after setting the key and registry addresses. */
static int part_node_check_key(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 0) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I32_WRAP_I64) &&
         op2(s, OP_GLOBAL_SET, KEY_BASE_G) &&
         op2(s, OP_LOCAL_GET, 6) && op2(s, OP_GLOBAL_SET, NODE_REGISTRY_G) &&
         op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 2) &&
         op2(s, OP_LOCAL_GET, 3) && op2(s, OP_LOCAL_GET, 4) && op2(s, OP_LOCAL_GET, 5) &&
         op2(s, OP_CALL, NODE_CHECK) && put_byte(s, OP_END);
}

static int part_node_exports(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 7) && put_name(s, "memory") && put_byte(s, 2) && put_uleb(s, 0) &&
         put_name(s, "node_hash") && put_byte(s, 0) && put_uleb(s, NODE_HASH) && put_name(s, "node_step") &&
         put_byte(s, 0) && put_uleb(s, NODE_STEP) && put_name(s, "chainZero") && put_byte(s, 0) &&
         put_uleb(s, NODE_CHAIN_ZERO) && put_name(s, "chainStep") && put_byte(s, 0) && put_uleb(s, NODE_CHAIN_STEP) &&
         put_name(s, "node_check") && put_byte(s, 0) && put_uleb(s, NODE_CHECK_KEY) && put_name(s, "check") &&
         put_byte(s, 0) && put_uleb(s, NODE_CHAIN_CHECK);
}

/* The TFHE kernel test module (S5 U2a): the FFT kernels of
   src/front/tfhe.c with one Wasm op for each C op, in the C order, so that
   C and Wasm give the same bits (Wasm has no fused multiply-add, TinyCC does
   not contract). The twiddle tables of tfhe_fft_init are the data section:
   Wasm does not compute cos or sin. Memory: bytes 0 .. 4 MiB are the stream
   input and the output block; the tables are at TFHE_BASE in the TfheFft
   order, then the scratch of polymul. */
enum {
  TFHE_HALF = 8 * TFHE_FFT_M, /* the im half of a TfheFourier, the high half of a polynomial */
  TFHE_BASE = NODE_HEAP_END,
  TFHE_TW_RE = TFHE_BASE,
  TFHE_TW_IM = TFHE_BASE + TFHE_HALF,
  TFHE_RT_RE = TFHE_BASE + 2 * TFHE_HALF,
  TFHE_RT_IM = TFHE_RT_RE + TFHE_HALF / 2,
  TFHE_FA = TFHE_BASE + 0x8000,
  TFHE_FB = TFHE_BASE + 0xC000,
  TFHE_ACC_F = TFHE_BASE + 0x10000,
  /* S5 U2b: the PBS scratch after ACC_F, then the keys that the host sets
     (run-wasm.mjs `--load`): the KSK words at WASM_TFHE_KSK (8 MiB), the bits of the BSK
     Fourier doubles after them. S5 U4b: the module minimum TFHE_PAGES
     covers the keys and the circuit registers after them. */
  TFHE_SMALL = TFHE_BASE + 0x14000,
  TFHE_SWITCHED = TFHE_BASE + 0x16000,
  TFHE_ACC = TFHE_BASE + 0x18000,
  TFHE_DIFF = TFHE_BASE + 0x20000,
  TFHE_DIGITS = TFHE_BASE + 0x28000,
  /* S5 U3b: the 5 LUTs of tfhe_radix_luts (the data section), then the
     radix scratch blocks. */
  TFHE_RLUT = TFHE_BASE + 0x30000,
  TFHE_RCARRY = TFHE_BASE + 0x48000,
  TFHE_RIN = TFHE_BASE + 0x50000,
  TFHE_RCMP = TFHE_BASE + 0x58000,
  TFHE_RACC = TFHE_BASE + 0x60000,
  /* S5 U4b: the 4 LUTs of fhe_luts, then the trivial block of 1 (the data
     section sets its body word). */
  TFHE_FLUT = TFHE_BASE + 0x68000,
  TFHE_FONE = TFHE_BASE + 0x78000,
  TFHE_BLOCK_BYTES = 8 * TFHE_BLOCK_WORDS,
  TFHE_RADIX_BYTES = TFHE_RADIX_BLOCKS * TFHE_BLOCK_BYTES,
  TFHE_RADIX_WORDS = TFHE_RADIX_BLOCKS * TFHE_BLOCK_WORDS,
  TFHE_KSK = WASM_TFHE_KSK,
  TFHE_KSK_ROW = 8 * (TFHE_LWE_N + 1),
  TFHE_BSK = TFHE_KSK + 8 * TFHE_KSK_WORDS,
  TFHE_KEY_END = TFHE_BSK + 8 * TFHE_BSK_FOURIER_DOUBLES,
  /* S5 U4b: the circuit registers after the keys (the host grows the memory
     only to the end of a key file). */
  TFHE_FRADIX = TFHE_KEY_END,
  TFHE_FBLOCK = TFHE_FRADIX + FHE_RADIX_REGS * TFHE_RADIX_BYTES,
  TFHE_FHE_END = TFHE_FBLOCK + FHE_BLOCK_REGS * TFHE_BLOCK_BYTES,
  TFHE_PAGES = (TFHE_FHE_END + 0xFFFF) / 0x10000 /* the module minimum covers TFHE_BASE .. TFHE_FHE_END */
};

/* The functions: the kernels, then the entries (contiguous at the end:
   the export loop goes over them). */
enum {
  TFHE_DIF,
  TFHE_DIT_INVERSE,
  TFHE_FORWARD,
  TFHE_MUL_ADD,
  TFHE_BACKWARD_ADD,
  TFHE_FROM_DOUBLE,
  TFHE_ZERO,
  TFHE_DECOMPOSE,
  TFHE_MONOMIAL,
  TFHE_SAMPLE_EXTRACT,
  TFHE_KEYSWITCH,
  TFHE_MODULUS_SWITCH,
  TFHE_CMUX,
  TFHE_BLIND_ROTATE,
  TFHE_PBS,
  TFHE_BLOCK_ADD,
  TFHE_RADIX_ACC,
  TFHE_BLOCK_SCALE,
  TFHE_BLOCK_PAIR,
  TFHE_PROPAGATE,
  TFHE_RADIX_ADD,
  TFHE_RADIX_SCALAR_MUL,
  TFHE_RADIX_LE,
  TFHE_RADIX_SUM,
  TFHE_ENTRY_FFT,
  TFHE_ENTRY_IFFT,
  TFHE_ENTRY_POLYMUL,
  TFHE_ENTRY_KS,
  TFHE_ENTRY_MS,
  TFHE_ENTRY_SE,
  TFHE_ENTRY_BR,
  TFHE_ENTRY_PBS,
  TFHE_ENTRY_RADD,
  TFHE_ENTRY_RMUL,
  TFHE_ENTRY_RLE,
  TFHE_ENTRY_RSUM4,
  TFHE_ENTRY_RSUM5,
  TFHE_ENTRY_TALLY4,
  TFHE_ENTRY_TALLY3,
  TFHE_ENTRY_THETA,
  TFHE_ENTRY_SETTLE,
  TFHE_ENTRY_CREDIT,
  TFHE_ENTRY_WITHDRAW,
  TFHE_ENTRY_AMD,
  TFHE_ENTRY_EXPAND,
  TFHE_FUNCS,
  TFHE_ENTRIES = TFHE_FUNCS - TFHE_ENTRY_FFT
};

/* A memory op at the byte offset OFFSET (align 3). */
static int mem_at(Sink *s, unsigned op, uint32_t offset) {
  return put_byte(s, op) && put_uleb(s, ALIGN_WORD) && put_uleb(s, offset);
}

/* Writes the N doubles of V, each low byte first. */
static int put_doubles(Sink *s, const double *v, size_t n) {
  uint64_t bits;
  size_t i;
  unsigned k;
  int ok = 1;
  for (i = 0; i < n && ok; i++) {
    memcpy(&bits, &v[i], sizeof bits);
    for (k = 0; k < 8 && ok; k++) ok = put_byte(s, (unsigned)(bits >> (8u * k)) & 0xFFu);
  }
  return ok;
}

static int f64_const(Sink *s, double v) {
  return put_byte(s, OP_F64_CONST) && put_doubles(s, &v, 1);
}

/* The local groups: N32 i32 locals, then N locals of TYPE; an empty group
   is not written. */
static int typed_locals(Sink *s, unsigned n32, unsigned n, unsigned type) {
  return put_uleb(s, (uint64_t)(n32 > 0) + (n > 0)) && (n32 == 0 || (put_uleb(s, n32) && put_byte(s, TYPE_I32))) &&
         (n == 0 || (put_uleb(s, n) && put_byte(s, type)));
}

/* N32 i32 locals, then NF f64 locals. */
static int tfhe_locals(Sink *s, unsigned n32, unsigned nf) {
  return typed_locals(s, n32, nf, TYPE_F64);
}

/* Pushes local A + local B (i32). */
static int add_locals(Sink *s, uint32_t a, uint32_t b) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && put_byte(s, OP_I32_ADD);
}

/* Pushes the f64 at local BASE + local INDEX + OFFSET. */
static int f64_at(Sink *s, uint32_t base, uint32_t index, uint32_t offset) {
  return add_locals(s, base, index) && mem_at(s, OP_F64_LOAD, offset);
}

/* Pushes the f64 at the address in local A. */
static int f64_get(Sink *s, uint32_t a) {
  return op2(s, OP_LOCAL_GET, a) && mem_at(s, OP_F64_LOAD, 0);
}

/* The f64 at the address in local DST := the f64 at local A OP the f64 at
   local B. */
static int f64_into(Sink *s, uint32_t dst, uint32_t a, uint32_t b, unsigned op) {
  return op2(s, OP_LOCAL_GET, dst) && f64_get(s, a) && f64_get(s, b) && put_byte(s, op) && mem_at(s, OP_F64_STORE, 0);
}

/* The f64 at the address in local DST := the f64 at local A OP local V. */
static int f64_with(Sink *s, uint32_t dst, uint32_t a, uint32_t v, unsigned op) {
  return op2(s, OP_LOCAL_GET, dst) && f64_get(s, a) && op2(s, OP_LOCAL_GET, v) && put_byte(s, op) &&
         mem_at(s, OP_F64_STORE, 0);
}

/* Pushes local A * local B OP local C * local D (f64). */
static int f64_cross(Sink *s, uint32_t a, uint32_t b, uint32_t c, uint32_t d, unsigned op) {
  return op2(s, OP_LOCAL_GET, a) && op2(s, OP_LOCAL_GET, b) && put_byte(s, OP_F64_MUL) && op2(s, OP_LOCAL_GET, c) &&
         op2(s, OP_LOCAL_GET, d) && put_byte(s, OP_F64_MUL) && put_byte(s, op);
}

/* Pushes the f64 at local A * local W OP the f64 at local B * local V. */
static int f64_mem_cross(Sink *s, uint32_t a, uint32_t w, uint32_t b, uint32_t v, unsigned op) {
  return f64_get(s, a) && op2(s, OP_LOCAL_GET, w) && put_byte(s, OP_F64_MUL) && f64_get(s, b) &&
         op2(s, OP_LOCAL_GET, v) && put_byte(s, OP_F64_MUL) && put_byte(s, op);
}

/* Pushes local X * T[j] OP local Y * U[j]: T and U are the tables at TA and
   UA, local J is the byte offset of j. */
static int twist_cross(Sink *s, uint32_t j, uint32_t x, uint32_t ta, uint32_t y, uint32_t ua, unsigned op) {
  return op2(s, OP_LOCAL_GET, x) && op2(s, OP_LOCAL_GET, j) && mem_at(s, OP_F64_LOAD, ta) && put_byte(s, OP_F64_MUL) &&
         op2(s, OP_LOCAL_GET, y) && op2(s, OP_LOCAL_GET, j) && mem_at(s, OP_F64_LOAD, ua) && put_byte(s, OP_F64_MUL) &&
         put_byte(s, op);
}

/* Pushes local V when LOCAL is set, else the i32 constant V. */
static int i32_operand(Sink *s, int local, uint32_t v) {
  return local ? op2(s, OP_LOCAL_GET, v) : i32_const(s, v);
}

static int loop_head(Sink *s) {
  return put_byte(s, OP_LOOP) && put_byte(s, TYPE_EMPTY);
}

/* The tail of a do-while loop on local I: I := I + STEP; repeat while I <
   LIMIT (unsigned). An operand is a local when its flag is set, else a
   constant. */
static int loop_tail(Sink *s, uint32_t i, int step_local, uint32_t step, int limit_local, uint32_t limit) {
  return op2(s, OP_LOCAL_GET, i) && i32_operand(s, step_local, step) && put_byte(s, OP_I32_ADD) &&
         op2(s, OP_LOCAL_TEE, i) && i32_operand(s, limit_local, limit) && put_byte(s, OP_I32_LT_U) &&
         op2(s, OP_BR_IF, 0) && put_byte(s, OP_END);
}

/* The locals of fft_dif and fft_dit_inverse after re (0) and im (1): the
   i32 loop counters and the byte addresses ra, rb, ia, ib of re[a], re[b],
   im[a], im[b], the byte offset tw of the root; the f64 root (wr, wi) and
   x, y (dr, di in fft_dif; vr, vi in fft_dit_inverse). */
enum {
  FFT_LEN = 2,
  FFT_HALF,
  FFT_STEP,
  FFT_START,
  FFT_J,
  FFT_RA,
  FFT_RB,
  FFT_IA,
  FFT_IB,
  FFT_TW,
  FFT_WR,
  FFT_WI,
  FFT_X,
  FFT_Y
};

/* a := start + j, b := a + half: ra, rb := re + 8a, re + 8b; ia, ib the
   same in im; tw := 8 j step; wr, wi := the root at tw (wi negated when
   INVERSE). */
static int fft_index(Sink *s, int inverse) {
  uint32_t k;
  int ok = 1;
  for (k = 0; k < 2 && ok; k++)
    ok = op2(s, OP_LOCAL_GET, k) && add_locals(s, FFT_START, FFT_J) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) &&
         put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_TEE, FFT_RA + 2u * k) && op2(s, OP_LOCAL_GET, FFT_HALF) &&
         i32_const(s, 3) && put_byte(s, OP_I32_SHL) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_SET, FFT_RB + 2u * k);
  return ok && op2(s, OP_LOCAL_GET, FFT_J) && op2(s, OP_LOCAL_GET, FFT_STEP) && put_byte(s, OP_I32_MUL) &&
         i32_const(s, 3) && put_byte(s, OP_I32_SHL) && op2(s, OP_LOCAL_TEE, FFT_TW) &&
         mem_at(s, OP_F64_LOAD, TFHE_RT_RE) && op2(s, OP_LOCAL_SET, FFT_WR) && op2(s, OP_LOCAL_GET, FFT_TW) &&
         mem_at(s, OP_F64_LOAD, TFHE_RT_IM) && (!inverse || put_byte(s, OP_F64_NEG)) && op2(s, OP_LOCAL_SET, FFT_WI);
}

/* The fft_dif butterfly: dr, di := re[a] - re[b], im[a] - im[b]; re[a] +=
   re[b]; im[a] += im[b]; re[b] := dr wr - di wi; im[b] := dr wi + di wr. */
static int dif_body(Sink *s, const void *arg) {
  (void)arg;
  return f64_get(s, FFT_RA) && f64_get(s, FFT_RB) && put_byte(s, OP_F64_SUB) && op2(s, OP_LOCAL_SET, FFT_X) &&
         f64_get(s, FFT_IA) && f64_get(s, FFT_IB) && put_byte(s, OP_F64_SUB) && op2(s, OP_LOCAL_SET, FFT_Y) &&
         f64_into(s, FFT_RA, FFT_RA, FFT_RB, OP_F64_ADD) && f64_into(s, FFT_IA, FFT_IA, FFT_IB, OP_F64_ADD) &&
         op2(s, OP_LOCAL_GET, FFT_RB) && f64_cross(s, FFT_X, FFT_WR, FFT_Y, FFT_WI, OP_F64_SUB) &&
         mem_at(s, OP_F64_STORE, 0) && op2(s, OP_LOCAL_GET, FFT_IB) &&
         f64_cross(s, FFT_X, FFT_WI, FFT_Y, FFT_WR, OP_F64_ADD) && mem_at(s, OP_F64_STORE, 0);
}

/* The fft_dit_inverse butterfly: vr, vi := re[b] wr - im[b] wi, re[b] wi +
   im[b] wr; re[b] := re[a] - vr; im[b] := im[a] - vi; re[a] += vr; im[a] +=
   vi. */
static int dit_body(Sink *s, const void *arg) {
  (void)arg;
  return f64_mem_cross(s, FFT_RB, FFT_WR, FFT_IB, FFT_WI, OP_F64_SUB) && op2(s, OP_LOCAL_SET, FFT_X) &&
         f64_mem_cross(s, FFT_RB, FFT_WI, FFT_IB, FFT_WR, OP_F64_ADD) && op2(s, OP_LOCAL_SET, FFT_Y) &&
         f64_with(s, FFT_RB, FFT_RA, FFT_X, OP_F64_SUB) && f64_with(s, FFT_IB, FFT_IA, FFT_Y, OP_F64_SUB) &&
         f64_with(s, FFT_RA, FFT_RA, FFT_X, OP_F64_ADD) && f64_with(s, FFT_IA, FFT_IA, FFT_Y, OP_F64_ADD);
}

/* The loops of fft_dif (len from M down to 2, step from 1 up) and of
   fft_dit_inverse (INVERSE: len from 2 up to M, step from M / 2 down); for
   start from 0 by len below M, for j from 0 below half: BODY. Every count is
   at least 1, so each loop is a do-while. */
static int fft_loops(Sink *s, int inverse, Part body) {
  int ok = tfhe_locals(s, FFT_WR - FFT_LEN, FFT_Y + 1u - FFT_WR) && i32_const(s, inverse ? 2u : TFHE_FFT_M) &&
           op2(s, OP_LOCAL_SET, FFT_LEN) && i32_const(s, inverse ? TFHE_FFT_M / 2u : 1u) &&
           op2(s, OP_LOCAL_SET, FFT_STEP) && loop_head(s) && op2(s, OP_LOCAL_GET, FFT_LEN) && i32_const(s, 1) &&
           put_byte(s, OP_I32_SHR_U) && op2(s, OP_LOCAL_SET, FFT_HALF) && i32_const(s, 0) &&
           op2(s, OP_LOCAL_SET, FFT_START) && loop_head(s) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, FFT_J) &&
           loop_head(s) && fft_index(s, inverse) && body(s, NULL) && loop_tail(s, FFT_J, 0, 1, 1, FFT_HALF) &&
           loop_tail(s, FFT_START, 1, FFT_LEN, 0, TFHE_FFT_M) && op2(s, OP_LOCAL_GET, FFT_STEP) && i32_const(s, 1) &&
           put_byte(s, inverse ? OP_I32_SHR_U : OP_I32_SHL) && op2(s, OP_LOCAL_SET, FFT_STEP) &&
           op2(s, OP_LOCAL_GET, FFT_LEN) && i32_const(s, 1) && put_byte(s, inverse ? OP_I32_SHL : OP_I32_SHR_U) &&
           op2(s, OP_LOCAL_TEE, FFT_LEN);
  return ok &&
         (inverse ? i32_const(s, 2u * TFHE_FFT_M) && put_byte(s, OP_I32_LT_U)
                  : i32_const(s, 2) && put_byte(s, OP_I32_GE_U)) &&
         op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* S8 U5 k3a (S8-NOTES D365): a call of the TFHE function F, at the
   function index base of S plus F. */
static int tfhe_call(Sink *s, uint32_t f) {
  return op2(s, OP_CALL, (uint64_t)s->fbase + f);
}

static int part_tfhe_dif(Sink *s, const void *arg) {
  (void)arg;
  return fft_loops(s, 0, dif_body);
}

static int part_tfhe_dit_inverse(Sink *s, const void *arg) {
  (void)arg;
  return fft_loops(s, 1, dit_body);
}

/* fft_forward (out, poly): for each j, with x, y the signed words j and j +
   M of poly: out.re[j] := x tw_re - y tw_im; out.im[j] := x tw_im + y
   tw_re; then fft_dif (out, out + 8M). */
enum { FWD_OUT, FWD_POLY, FWD_J, FWD_X, FWD_Y };

static int part_tfhe_forward(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 2) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, FWD_J) && loop_head(s) &&
         add_locals(s, FWD_POLY, FWD_J) && mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_F64_CONVERT_I64_S) &&
         op2(s, OP_LOCAL_SET, FWD_X) && add_locals(s, FWD_POLY, FWD_J) && mem_at(s, OP_I64_LOAD, TFHE_HALF) &&
         put_byte(s, OP_F64_CONVERT_I64_S) && op2(s, OP_LOCAL_SET, FWD_Y) && add_locals(s, FWD_OUT, FWD_J) &&
         twist_cross(s, FWD_J, FWD_X, TFHE_TW_RE, FWD_Y, TFHE_TW_IM, OP_F64_SUB) && mem_at(s, OP_F64_STORE, 0) &&
         add_locals(s, FWD_OUT, FWD_J) && twist_cross(s, FWD_J, FWD_X, TFHE_TW_IM, FWD_Y, TFHE_TW_RE, OP_F64_ADD) &&
         mem_at(s, OP_F64_STORE, TFHE_HALF) && loop_tail(s, FWD_J, 0, 8, 0, TFHE_HALF) &&
         op2(s, OP_LOCAL_GET, FWD_OUT) && op2(s, OP_LOCAL_GET, FWD_OUT) && i32_const(s, TFHE_HALF) &&
         put_byte(s, OP_I32_ADD) && tfhe_call(s, TFHE_DIF) && put_byte(s, OP_END);
}

/* fourier_mul_add (acc, a, b_re, b_im): acc.re[j] += a.re b_re - a.im b_im;
   acc.im[j] += a.re b_im + a.im b_re. */
enum { MA_ACC, MA_A, MA_BRE, MA_BIM, MA_J };

static int part_tfhe_mul_add(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, MA_J) && loop_head(s) &&
         add_locals(s, MA_ACC, MA_J) && f64_at(s, MA_ACC, MA_J, 0) && f64_at(s, MA_A, MA_J, 0) &&
         f64_at(s, MA_BRE, MA_J, 0) && put_byte(s, OP_F64_MUL) && f64_at(s, MA_A, MA_J, TFHE_HALF) &&
         f64_at(s, MA_BIM, MA_J, 0) && put_byte(s, OP_F64_MUL) && put_byte(s, OP_F64_SUB) && put_byte(s, OP_F64_ADD) &&
         mem_at(s, OP_F64_STORE, 0) && add_locals(s, MA_ACC, MA_J) && f64_at(s, MA_ACC, MA_J, TFHE_HALF) &&
         f64_at(s, MA_A, MA_J, 0) && f64_at(s, MA_BIM, MA_J, 0) && put_byte(s, OP_F64_MUL) &&
         f64_at(s, MA_A, MA_J, TFHE_HALF) && f64_at(s, MA_BRE, MA_J, 0) && put_byte(s, OP_F64_MUL) &&
         put_byte(s, OP_F64_ADD) && put_byte(s, OP_F64_ADD) && mem_at(s, OP_F64_STORE, TFHE_HALF) &&
         loop_tail(s, MA_J, 0, 8, 0, TFHE_HALF) && put_byte(s, OP_END);
}

/* fft_backward_add (poly, in): fft_dit_inverse (in, in + 8M); for each j,
   xr, xi := in.re[j] scale, in.im[j] scale (scale = 1 / M, exact); poly[j]
   += torus_from_double (xr tw_re + xi tw_im); poly[j + M] +=
   torus_from_double (xi tw_re - xr tw_im). */
enum { BWD_POLY, BWD_IN, BWD_J, BWD_XR, BWD_XI };

static int part_tfhe_backward_add(Sink *s, const void *arg) {
  const double scale = 1.0 / (double)TFHE_FFT_M;
  (void)arg;
  return tfhe_locals(s, 1, 2) && op2(s, OP_LOCAL_GET, BWD_IN) && op2(s, OP_LOCAL_GET, BWD_IN) &&
         i32_const(s, TFHE_HALF) && put_byte(s, OP_I32_ADD) && tfhe_call(s, TFHE_DIT_INVERSE) &&
         i32_const(s, 0) && op2(s, OP_LOCAL_SET, BWD_J) && loop_head(s) && f64_at(s, BWD_IN, BWD_J, 0) &&
         f64_const(s, scale) && put_byte(s, OP_F64_MUL) && op2(s, OP_LOCAL_SET, BWD_XR) &&
         f64_at(s, BWD_IN, BWD_J, TFHE_HALF) && f64_const(s, scale) && put_byte(s, OP_F64_MUL) &&
         op2(s, OP_LOCAL_SET, BWD_XI) && add_locals(s, BWD_POLY, BWD_J) && add_locals(s, BWD_POLY, BWD_J) &&
         mem_at(s, OP_I64_LOAD, 0) && twist_cross(s, BWD_J, BWD_XR, TFHE_TW_RE, BWD_XI, TFHE_TW_IM, OP_F64_ADD) &&
         tfhe_call(s, TFHE_FROM_DOUBLE) && put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, 0) &&
         add_locals(s, BWD_POLY, BWD_J) && add_locals(s, BWD_POLY, BWD_J) && mem_at(s, OP_I64_LOAD, TFHE_HALF) &&
         twist_cross(s, BWD_J, BWD_XI, TFHE_TW_RE, BWD_XR, TFHE_TW_IM, OP_F64_SUB) &&
         tfhe_call(s, TFHE_FROM_DOUBLE) && put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, TFHE_HALF) &&
         loop_tail(s, BWD_J, 0, 8, 0, TFHE_HALF) && put_byte(s, OP_END);
}

/* torus_from_double (x): r := nearest (x) (ties to even); in [-2^63, 2^63)
   it is the signed truncation; else r -= floor (r 2^-64 + 0.5) 2^64, r -=
   2^64 when r >= 2^63, then the truncation (src/front/tfhe.c). */
static int part_tfhe_from_double(Sink *s, const void *arg) {
  const double p63 = 9223372036854775808.0;
  const double p64 = 18446744073709551616.0;
  (void)arg;
  return tfhe_locals(s, 0, 1) && op2(s, OP_LOCAL_GET, 0) && put_byte(s, OP_F64_NEAREST) && op2(s, OP_LOCAL_TEE, 1) &&
         f64_const(s, -p63) && put_byte(s, OP_F64_GE) && op2(s, OP_LOCAL_GET, 1) && f64_const(s, p63) &&
         put_byte(s, OP_F64_LT) && put_byte(s, OP_I32_AND) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_TRUNC_F64_S) && put_byte(s, OP_RETURN) && put_byte(s, OP_END) &&
         op2(s, OP_LOCAL_GET, 1) && op2(s, OP_LOCAL_GET, 1) && f64_const(s, 1.0 / p64) && put_byte(s, OP_F64_MUL) &&
         f64_const(s, 0.5) && put_byte(s, OP_F64_ADD) && put_byte(s, OP_F64_FLOOR) && f64_const(s, p64) &&
         put_byte(s, OP_F64_MUL) && put_byte(s, OP_F64_SUB) && op2(s, OP_LOCAL_TEE, 1) && f64_const(s, p63) &&
         put_byte(s, OP_F64_GE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, 1) &&
         f64_const(s, p64) && put_byte(s, OP_F64_SUB) && op2(s, OP_LOCAL_SET, 1) && put_byte(s, OP_END) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_I64_TRUNC_F64_S) && put_byte(s, OP_END);
}

/* zero (addr, words): the WORDS words from ADDR := 0 (WORDS at least 1). */
static int part_tfhe_zero(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 0, 0) && op2(s, OP_LOCAL_GET, 0) && op2(s, OP_LOCAL_GET, 1) && i32_const(s, 3) &&
         put_byte(s, OP_I32_SHL) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_SET, 1) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, 0) && i64_const(s, 0) && mem_at(s, OP_I64_STORE, 0) && loop_tail(s, 0, 0, 8, 1, 1) &&
         put_byte(s, OP_END);
}

/* S5 U2b: the PBS kernels of src/front/tfhe.c, one Wasm op for each C op,
   in the C order. The i64 values hold the bits of the C uint64_t and
   int64_t values. */

/* decompose (x, base_log, level, digits), all i64: as decompose in
   src/front/tfhe.c; digit l - 1 is the word at the address DIGITS + 8 (l -
   1). The level is at least 1 (a do-while). */
enum { DEC_X, DEC_LOG, DEC_LEVEL, DEC_DIGITS, DEC_BASE, DEC_STATE, DEC_DIGIT, DEC_L };

/* Pushes base_log level, the total of decompose (i64). */
static int dec_total(Sink *s) {
  return op2(s, OP_LOCAL_GET, DEC_LOG) && op2(s, OP_LOCAL_GET, DEC_LEVEL) && put_byte(s, OP_I64_MUL);
}

/* state += 1, the carry of a negative digit. */
static int dec_carry(Sink *s) {
  return op2(s, OP_LOCAL_GET, DEC_STATE) &&
         i64_const(s, 1) && put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, DEC_STATE);
}

/* Pushes local L - 1 (i64). */
static int minus_one(Sink *s, uint32_t l) {
  return op2(s, OP_LOCAL_GET, l) && i64_const(s, 1) && put_byte(s, OP_I64_SUB);
}

static int part_tfhe_decompose(Sink *s, const void *arg) {
  (void)arg;
  return i64_locals(s, DEC_L + 1u - DEC_BASE) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, DEC_LOG) &&
         put_byte(s, OP_I64_SHL) && op2(s, OP_LOCAL_SET, DEC_BASE) && op2(s, OP_LOCAL_GET, DEC_X) &&
         i64_const(s, 1) && i64_const(s, 63) && dec_total(s) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, 64) && dec_total(s) && put_byte(s, OP_I64_SUB) &&
         put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, DEC_STATE) && op2(s, OP_LOCAL_GET, DEC_LEVEL) &&
         op2(s, OP_LOCAL_SET, DEC_L) && loop_head(s) && op2(s, OP_LOCAL_GET, DEC_STATE) && minus_one(s, DEC_BASE) &&
         put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_SET, DEC_DIGIT) && op2(s, OP_LOCAL_GET, DEC_STATE) &&
         op2(s, OP_LOCAL_GET, DEC_LOG) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, DEC_STATE) &&
         op2(s, OP_LOCAL_GET, DEC_DIGITS) && minus_one(s, DEC_L) && i64_const(s, 3) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_GET, DEC_DIGIT) &&
         op2(s, OP_LOCAL_GET, DEC_BASE) && i64_const(s, 1) && put_byte(s, OP_I64_SHR_U) && put_byte(s, OP_I64_GE_U) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_I64) && op2(s, OP_LOCAL_GET, DEC_DIGIT) &&
         op2(s, OP_LOCAL_GET, DEC_BASE) && put_byte(s, OP_I64_SUB) && dec_carry(s) && put_byte(s, OP_ELSE) &&
         op2(s, OP_LOCAL_GET, DEC_DIGIT) && put_byte(s, OP_END) && mem_at(s, OP_I64_STORE, 0) &&
         minus_one(s, DEC_L) && op2(s, OP_LOCAL_TEE, DEC_L) && i64_const(s, 0) && put_byte(s, OP_I64_NE) &&
         op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* monomial (out, in, power), i32: OUT := X^POWER IN mod X^N + 1, with
   POWER below 2N, as poly_monomial_mul. */
enum { MON_OUT, MON_IN, MON_POWER, MON_J, MON_K };

/* Pushes local B + 8 local I (i32). */
static int word_at(Sink *s, uint32_t b, uint32_t i) {
  return op2(s, OP_LOCAL_GET, b) && op2(s, OP_LOCAL_GET, i) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) &&
         put_byte(s, OP_I32_ADD);
}

static int part_tfhe_monomial(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 2, 0) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, MON_J) && loop_head(s) &&
         add_locals(s, MON_J, MON_POWER) && op2(s, OP_LOCAL_TEE, MON_K) && i32_const(s, 2u * TFHE_POLY_N) &&
         put_byte(s, OP_I32_GE_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, MON_K) &&
         i32_const(s, 2u * TFHE_POLY_N) && put_byte(s, OP_I32_SUB) && op2(s, OP_LOCAL_SET, MON_K) &&
         put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, MON_K) && i32_const(s, TFHE_POLY_N) &&
         put_byte(s, OP_I32_LT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && word_at(s, MON_OUT, MON_K) &&
         word_at(s, MON_IN, MON_J) && mem_at(s, OP_I64_LOAD, 0) && mem_at(s, OP_I64_STORE, 0) &&
         put_byte(s, OP_ELSE) && word_at(s, MON_OUT, MON_K) && i32_const(s, 8u * TFHE_POLY_N) &&
         put_byte(s, OP_I32_SUB) && i64_const(s, 0) && word_at(s, MON_IN, MON_J) && mem_at(s, OP_I64_LOAD, 0) &&
         put_byte(s, OP_I64_SUB) && mem_at(s, OP_I64_STORE, 0) && put_byte(s, OP_END) &&
         loop_tail(s, MON_J, 0, 1, 0, TFHE_POLY_N) && put_byte(s, OP_END);
}

/* sample_extract (out, acc), i32: the LWE of the constant coefficient of
   the GLWE ACC (mask, then body), as tfhe_sample_extract. */
enum { SE_OUT, SE_ACC, SE_J };

/* Pushes acc[N - j] (local SE_J is 8 j). */
static int se_mirror(Sink *s) {
  return op2(s, OP_LOCAL_GET, SE_ACC) && i32_const(s, 8u * TFHE_POLY_N) && op2(s, OP_LOCAL_GET, SE_J) &&
         put_byte(s, OP_I32_SUB) && put_byte(s, OP_I32_ADD) && mem_at(s, OP_I64_LOAD, 0);
}

static int part_tfhe_sample_extract(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && op2(s, OP_LOCAL_GET, SE_OUT) && op2(s, OP_LOCAL_GET, SE_ACC) &&
         mem_at(s, OP_I64_LOAD, 0) && mem_at(s, OP_I64_STORE, 0) && i32_const(s, 8) && op2(s, OP_LOCAL_SET, SE_J) &&
         loop_head(s) && add_locals(s, SE_OUT, SE_J) && i64_const(s, 0) && se_mirror(s) && put_byte(s, OP_I64_SUB) &&
         mem_at(s, OP_I64_STORE, 0) && loop_tail(s, SE_J, 0, 8, 0, 8u * TFHE_POLY_N) &&
         op2(s, OP_LOCAL_GET, SE_OUT) && op2(s, OP_LOCAL_GET, SE_ACC) && mem_at(s, OP_I64_LOAD, 8u * TFHE_POLY_N) &&
         mem_at(s, OP_I64_STORE, 8u * TFHE_BIG_N) && put_byte(s, OP_END);
}

/* keyswitch (out, in), i32: the LWE of IN under the small key, as
   tfhe_keyswitch: the digits of each mask word (at TFHE_DIGITS) times the
   KSK rows at the key base (KEY_BASE_G); a zero digit skips its row. */
enum { KS_OUT, KS_IN, KS_J, KS_L, KS_ROW, KS_I, KS_DIGIT };

static int part_tfhe_keyswitch(Sink *s, const void *arg) {
  (void)arg;
  return typed_locals(s, KS_DIGIT - KS_J, 1, TYPE_I64) && op2(s, OP_LOCAL_GET, KS_OUT) &&
         i32_const(s, TFHE_LWE_N) && tfhe_call(s, TFHE_ZERO) && op2(s, OP_LOCAL_GET, KS_OUT) &&
         op2(s, OP_LOCAL_GET, KS_IN) && mem_at(s, OP_I64_LOAD, 8u * TFHE_BIG_N) &&
         mem_at(s, OP_I64_STORE, 8u * TFHE_LWE_N) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, KS_J) && loop_head(s) &&
         word_at(s, KS_IN, KS_J) && mem_at(s, OP_I64_LOAD, 0) && i64_const(s, TFHE_KS_BASE_LOG) &&
         i64_const(s, TFHE_KS_LEVEL) && i64_const(s, TFHE_DIGITS) && tfhe_call(s, TFHE_DECOMPOSE) &&
         i32_const(s, 0) && op2(s, OP_LOCAL_SET, KS_L) && loop_head(s) && op2(s, OP_LOCAL_GET, KS_J) &&
         i32_const(s, TFHE_KS_LEVEL) && put_byte(s, OP_I32_MUL) && op2(s, OP_LOCAL_GET, KS_L) &&
         put_byte(s, OP_I32_ADD) && i32_const(s, TFHE_KSK_ROW) && put_byte(s, OP_I32_MUL) &&
         op2(s, OP_GLOBAL_GET, KEY_BASE_G) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_SET, KS_ROW) &&
         op2(s, OP_LOCAL_GET, KS_L) && i32_const(s, 3) &&
         put_byte(s, OP_I32_SHL) && mem_at(s, OP_I64_LOAD, TFHE_DIGITS) && op2(s, OP_LOCAL_TEE, KS_DIGIT) &&
         i64_const(s, 0) && put_byte(s, OP_I64_NE) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         i32_const(s, 0) && op2(s, OP_LOCAL_SET, KS_I) && loop_head(s) && add_locals(s, KS_OUT, KS_I) &&
         add_locals(s, KS_OUT, KS_I) && mem_at(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_GET, KS_DIGIT) &&
         add_locals(s, KS_ROW, KS_I) && mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_I64_MUL) &&
         put_byte(s, OP_I64_SUB) && mem_at(s, OP_I64_STORE, 0) && loop_tail(s, KS_I, 0, 8, 0, TFHE_KSK_ROW) &&
         put_byte(s, OP_END) && loop_tail(s, KS_L, 0, 1, 0, TFHE_KS_LEVEL) &&
         loop_tail(s, KS_J, 0, 1, 0, TFHE_BIG_N) && put_byte(s, OP_END);
}

/* modulus_switch (out, in), i32: the mask words of IN rounded to 2N, the
   body corrected by the sum of the halved errors, as tfhe_modulus_switch
   (i64.div_s is the C division, to zero). */
enum { MS_OUT, MS_IN, MS_I, MS_SW, MS_ERR, MS_HALF, MS_SUM, MS_SHD };

static int part_tfhe_modulus_switch(Sink *s, const void *arg) {
  const uint64_t shift = 64u - TFHE_LOG_2N;
  const uint64_t half_case = (uint64_t)1 << (shift - 1u);
  (void)arg;
  return typed_locals(s, 1, MS_SHD + 1u - MS_SW, TYPE_I64) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, MS_I) &&
         loop_head(s) && add_locals(s, MS_IN, MS_I) && mem_at(s, OP_I64_LOAD, 0) && i64_const(s, half_case) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, shift) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_SET, MS_SW) &&
         op2(s, OP_LOCAL_GET, MS_SW) && i64_const(s, shift) && put_byte(s, OP_I64_SHL) &&
         add_locals(s, MS_IN, MS_I) && mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_I64_SUB) &&
         op2(s, OP_LOCAL_TEE, MS_ERR) && i64_const(s, 2) && put_byte(s, OP_I64_DIV_S) && op2(s, OP_LOCAL_SET, MS_HALF) &&
         op2(s, OP_LOCAL_GET, MS_SHD) && i64_const(s, 2) && op2(s, OP_LOCAL_GET, MS_HALF) && put_byte(s, OP_I64_MUL) &&
         op2(s, OP_LOCAL_GET, MS_ERR) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, MS_SHD) && op2(s, OP_LOCAL_GET, MS_SUM) && op2(s, OP_LOCAL_GET, MS_HALF) &&
         put_byte(s, OP_I64_ADD) && op2(s, OP_LOCAL_SET, MS_SUM) && add_locals(s, MS_OUT, MS_I) &&
         op2(s, OP_LOCAL_GET, MS_SW) && mem_at(s, OP_I64_STORE, 0) && loop_tail(s, MS_I, 0, 8, 0, 8u * TFHE_LWE_N) &&
         op2(s, OP_LOCAL_GET, MS_SUM) && op2(s, OP_LOCAL_GET, MS_SHD) && i64_const(s, 2) &&
         put_byte(s, OP_I64_DIV_S) && put_byte(s, OP_I64_SUB) && op2(s, OP_LOCAL_SET, MS_SUM) &&
         op2(s, OP_LOCAL_GET, MS_OUT) && op2(s, OP_LOCAL_GET, MS_IN) && mem_at(s, OP_I64_LOAD, 8u * TFHE_LWE_N) &&
         op2(s, OP_LOCAL_GET, MS_SUM) && i64_const(s, half_case) && put_byte(s, OP_I64_SUB) &&
         put_byte(s, OP_I64_ADD) && i64_const(s, half_case) && put_byte(s, OP_I64_ADD) && i64_const(s, shift) &&
         put_byte(s, OP_I64_SHR_U) && mem_at(s, OP_I64_STORE, 8u * TFHE_LWE_N) && put_byte(s, OP_END);
}

/* Pushes the i32 constant BASE + local L. */
static int const_plus(Sink *s, uint32_t base, uint32_t l) {
  return i32_const(s, base) && op2(s, OP_LOCAL_GET, l) && put_byte(s, OP_I32_ADD);
}

/* cmux (acc, i, a), i32: the loop body of tfhe_blind_rotate for the mask
   word i (a != 0), in the C order. For p < 2: DIFF_p := X^a ACC_p; each
   word of DIFF_p := digit 0 of decompose (DIFF_p[j] - ACC_p[j]); FA_p :=
   forward (DIFF_p). For t < 2: ACC_F := 0; for p < 2: mul_add (ACC_F, FA_p,
   the BSK row (i, p, t)); backward_add (ACC_t, ACC_F). P and T are the byte
   offsets 0x4000 p and 0x4000 t, X is P + J. The row (i, p, t) is at
   TFHE_BSK + 0x4000 (4i + 2p + t) = TFHE_BSK + (i << 16) + 2P + T. */
enum { CM_ACC, CM_I, CM_A, CM_P, CM_J, CM_X, CM_T, CM_ROW };

static int part_tfhe_cmux(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, CM_ROW + 1u - CM_P, 0) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, CM_P) && loop_head(s) &&
         const_plus(s, TFHE_DIFF, CM_P) && add_locals(s, CM_ACC, CM_P) && op2(s, OP_LOCAL_GET, CM_A) &&
         tfhe_call(s, TFHE_MONOMIAL) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, CM_J) && loop_head(s) &&
         add_locals(s, CM_P, CM_J) && op2(s, OP_LOCAL_TEE, CM_X) && mem_at(s, OP_I64_LOAD, TFHE_DIFF) &&
         add_locals(s, CM_ACC, CM_X) && mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_I64_SUB) &&
         i64_const(s, TFHE_PBS_BASE_LOG) && i64_const(s, TFHE_PBS_LEVEL) && i64_const(s, TFHE_DIGITS) &&
         tfhe_call(s, TFHE_DECOMPOSE) && op2(s, OP_LOCAL_GET, CM_X) && i32_const(s, 0) &&
         mem_at(s, OP_I64_LOAD, TFHE_DIGITS) && mem_at(s, OP_I64_STORE, TFHE_DIFF) &&
         loop_tail(s, CM_J, 0, 8, 0, 8u * TFHE_POLY_N) && const_plus(s, TFHE_FA, CM_P) &&
         const_plus(s, TFHE_DIFF, CM_P) && tfhe_call(s, TFHE_FORWARD) &&
         loop_tail(s, CM_P, 0, 8u * TFHE_POLY_N, 0, 16u * TFHE_POLY_N) && i32_const(s, 0) &&
         op2(s, OP_LOCAL_SET, CM_T) && loop_head(s) && i32_const(s, TFHE_ACC_F) && i32_const(s, TFHE_POLY_N) &&
         tfhe_call(s, TFHE_ZERO) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, CM_P) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, CM_I) && i32_const(s, 16) && put_byte(s, OP_I32_SHL) && op2(s, OP_LOCAL_GET, CM_P) &&
         i32_const(s, 1) && put_byte(s, OP_I32_SHL) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_GET, CM_T) &&
         put_byte(s, OP_I32_ADD) && op2(s, OP_GLOBAL_GET, KEY_BASE_G) && i32_const(s, 8 * TFHE_KSK_WORDS) &&
         put_byte(s, OP_I32_ADD) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_SET, CM_ROW) &&
         i32_const(s, TFHE_ACC_F) && const_plus(s, TFHE_FA, CM_P) &&
         op2(s, OP_LOCAL_GET, CM_ROW) && op2(s, OP_LOCAL_GET, CM_ROW) && i32_const(s, TFHE_HALF) &&
         put_byte(s, OP_I32_ADD) && tfhe_call(s, TFHE_MUL_ADD) &&
         loop_tail(s, CM_P, 0, 8u * TFHE_POLY_N, 0, 16u * TFHE_POLY_N) && add_locals(s, CM_ACC, CM_T) &&
         i32_const(s, TFHE_ACC_F) && tfhe_call(s, TFHE_BACKWARD_ADD) &&
         loop_tail(s, CM_T, 0, 8u * TFHE_POLY_N, 0, 16u * TFHE_POLY_N) && put_byte(s, OP_END);
}

/* blind_rotate (acc, switched, lut), i32: as tfhe_blind_rotate. ACC := (0,
   X^power LUT) with power = 2N - body, or 0 when body = 0 (a select on the
   body); then a cmux for each mask word a != 0. */
enum { ROT_ACC, ROT_SW, ROT_LUT, ROT_BODY, ROT_I, ROT_A };

static int part_tfhe_blind_rotate(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, ROT_A + 1u - ROT_BODY, 0) && op2(s, OP_LOCAL_GET, ROT_SW) &&
         mem_at(s, OP_I64_LOAD, 8u * TFHE_LWE_N) && put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_SET, ROT_BODY) &&
         op2(s, OP_LOCAL_GET, ROT_ACC) && i32_const(s, TFHE_POLY_N) && tfhe_call(s, TFHE_ZERO) &&
         op2(s, OP_LOCAL_GET, ROT_ACC) && i32_const(s, 8u * TFHE_POLY_N) && put_byte(s, OP_I32_ADD) &&
         op2(s, OP_LOCAL_GET, ROT_LUT) && i32_const(s, 2u * TFHE_POLY_N) && op2(s, OP_LOCAL_GET, ROT_BODY) &&
         put_byte(s, OP_I32_SUB) && i32_const(s, 0) && op2(s, OP_LOCAL_GET, ROT_BODY) && put_byte(s, OP_SELECT) &&
         tfhe_call(s, TFHE_MONOMIAL) && i32_const(s, 0) && op2(s, OP_LOCAL_SET, ROT_I) && loop_head(s) &&
         word_at(s, ROT_SW, ROT_I) && mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_I32_WRAP_I64) &&
         op2(s, OP_LOCAL_TEE, ROT_A) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         op2(s, OP_LOCAL_GET, ROT_ACC) && op2(s, OP_LOCAL_GET, ROT_I) && op2(s, OP_LOCAL_GET, ROT_A) &&
         tfhe_call(s, TFHE_CMUX) && put_byte(s, OP_END) && loop_tail(s, ROT_I, 0, 1, 0, TFHE_LWE_N) &&
         put_byte(s, OP_END);
}

/* pbs (out, in, lut), i32: as tfhe_pbs, with the scratch at TFHE_SMALL,
   TFHE_SWITCHED and TFHE_ACC. */
static int part_tfhe_bootstrap(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 0, 0) && i32_const(s, TFHE_SMALL) && op2(s, OP_LOCAL_GET, 1) &&
         tfhe_call(s, TFHE_KEYSWITCH) && i32_const(s, TFHE_SWITCHED) && i32_const(s, TFHE_SMALL) &&
         tfhe_call(s, TFHE_MODULUS_SWITCH) && i32_const(s, TFHE_ACC) && i32_const(s, TFHE_SWITCHED) &&
         op2(s, OP_LOCAL_GET, 2) && tfhe_call(s, TFHE_BLIND_ROTATE) && op2(s, OP_LOCAL_GET, 0) &&
         i32_const(s, TFHE_ACC) && tfhe_call(s, TFHE_SAMPLE_EXTRACT) && put_byte(s, OP_END);
}

/* S5 U3b: the radix kernels of src/front/tfhe.c, in the C order. A radix is
   TFHE_RADIX_BLOCKS blocks of TFHE_BLOCK_BYTES; LUT id is at TFHE_RLUT +
   0x4000 id. The params are locals RAD_A .. RAD_C, the first i32 local
   after them is RAD_C (2 params) or RAD_I (3 params). */
enum { RAD_A, RAD_B, RAD_C, RAD_I };

/* Pushes the address of LUT ID. */
static int rlut(Sink *s, unsigned id) {
  return i32_const(s, TFHE_RLUT + 0x4000u * id);
}

/* (dst, src): dst += src, word by word, over BYTES. */
static int add_words_body(Sink *s, uint32_t bytes) {
  return tfhe_locals(s, 1, 0) && loop_head(s) && add_locals(s, RAD_A, RAD_C) && add_locals(s, RAD_A, RAD_C) &&
         mem_at(s, OP_I64_LOAD, 0) && add_locals(s, RAD_B, RAD_C) && mem_at(s, OP_I64_LOAD, 0) &&
         put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, 0) && loop_tail(s, RAD_C, 0, 8, 0, bytes) &&
         put_byte(s, OP_END);
}

/* block_add (dst, src): tfhe_block_add. */
static int part_tfhe_block_add(Sink *s, const void *arg) {
  (void)arg;
  return add_words_body(s, TFHE_BLOCK_BYTES);
}

/* radix_acc (dst, src): radix_add_blocks. */
static int part_tfhe_radix_acc(Sink *s, const void *arg) {
  (void)arg;
  return add_words_body(s, TFHE_RADIX_BYTES);
}

/* block_scale (dst, c), c i64: tfhe_block_scale. */
static int part_tfhe_block_scale(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && loop_head(s) && add_locals(s, RAD_A, RAD_C) && add_locals(s, RAD_A, RAD_C) &&
         mem_at(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_GET, RAD_B) && put_byte(s, OP_I64_MUL) &&
         mem_at(s, OP_I64_STORE, 0) && loop_tail(s, RAD_C, 0, 8, 0, TFHE_BLOCK_BYTES) && put_byte(s, OP_END);
}

/* block_pair (h, l): block_pair into TFHE_RIN (4 h + l). */
static int part_tfhe_block_pair(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 0, 0) && i32_const(s, TFHE_RIN) && i32_const(s, TFHE_BLOCK_WORDS) && tfhe_call(s, TFHE_ZERO) && i32_const(s, TFHE_RIN) &&
         op2(s, OP_LOCAL_GET, RAD_A) && tfhe_call(s, TFHE_BLOCK_ADD) && i32_const(s, TFHE_RIN) &&
         i64_const(s, TFHE_MSG_MOD) && tfhe_call(s, TFHE_BLOCK_SCALE) && i32_const(s, TFHE_RIN) &&
         op2(s, OP_LOCAL_GET, RAD_B) && tfhe_call(s, TFHE_BLOCK_ADD) && put_byte(s, OP_END);
}

/* propagate (r): tfhe_radix_propagate. The MSG PBS of block i goes in place:
   the PBS reads its input (the key switch) before it writes its output. */
enum { PROP_R, PROP_J, PROP_P };

static int part_tfhe_propagate(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 2, 0) && loop_head(s) && op2(s, OP_LOCAL_GET, PROP_R) && op2(s, OP_LOCAL_GET, PROP_J) &&
         i32_const(s, TFHE_BLOCK_BYTES) && put_byte(s, OP_I32_MUL) && put_byte(s, OP_I32_ADD) &&
         op2(s, OP_LOCAL_SET, PROP_P) && i32_const(s, TFHE_RCARRY) && op2(s, OP_LOCAL_GET, PROP_P) &&
         rlut(s, TFHE_LUT_CARRY) && tfhe_call(s, TFHE_PBS) && op2(s, OP_LOCAL_GET, PROP_P) &&
         op2(s, OP_LOCAL_GET, PROP_P) && rlut(s, TFHE_LUT_MSG) && tfhe_call(s, TFHE_PBS) &&
         op2(s, OP_LOCAL_GET, PROP_P) && i32_const(s, TFHE_BLOCK_BYTES) && put_byte(s, OP_I32_ADD) &&
         i32_const(s, TFHE_RCARRY) && tfhe_call(s, TFHE_BLOCK_ADD) &&
         loop_tail(s, PROP_J, 0, 1, 0, TFHE_RADIX_BLOCKS - 1u) && op2(s, OP_LOCAL_GET, PROP_R) &&
         i32_const(s, (TFHE_RADIX_BLOCKS - 1u) * TFHE_BLOCK_BYTES) && put_byte(s, OP_I32_ADD) &&
         op2(s, OP_LOCAL_TEE, PROP_P) && op2(s, OP_LOCAL_GET, PROP_P) && rlut(s, TFHE_LUT_MSG) &&
         tfhe_call(s, TFHE_PBS) && put_byte(s, OP_END);
}

/* radix_add (out, x, y): tfhe_radix_add (out := 0 + x, as the memcpy). */
static int part_tfhe_radix_add(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 0, 0) && op2(s, OP_LOCAL_GET, RAD_A) && i32_const(s, TFHE_RADIX_WORDS) &&
         tfhe_call(s, TFHE_ZERO) && op2(s, OP_LOCAL_GET, RAD_A) && op2(s, OP_LOCAL_GET, RAD_B) &&
         tfhe_call(s, TFHE_RADIX_ACC) && op2(s, OP_LOCAL_GET, RAD_A) && op2(s, OP_LOCAL_GET, RAD_C) &&
         tfhe_call(s, TFHE_RADIX_ACC) && op2(s, OP_LOCAL_GET, RAD_A) && tfhe_call(s, TFHE_PROPAGATE) &&
         put_byte(s, OP_END);
}

/* radix_scalar_mul (out, bit, a), a i64: tfhe_radix_scalar_mul; a shifts
   right by 2 for each block. */
static int part_tfhe_radix_scalar_mul(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && loop_head(s) && add_locals(s, RAD_A, RAD_I) && i32_const(s, TFHE_BLOCK_WORDS) &&
         tfhe_call(s, TFHE_ZERO) && add_locals(s, RAD_A, RAD_I) && op2(s, OP_LOCAL_GET, RAD_B) &&
         tfhe_call(s, TFHE_BLOCK_ADD) && add_locals(s, RAD_A, RAD_I) && op2(s, OP_LOCAL_GET, RAD_C) &&
         i64_const(s, TFHE_MSG_MOD - 1u) && put_byte(s, OP_I64_AND) && tfhe_call(s, TFHE_BLOCK_SCALE) &&
         op2(s, OP_LOCAL_GET, RAD_C) && i64_const(s, 2) && put_byte(s, OP_I64_SHR_U) &&
         op2(s, OP_LOCAL_SET, RAD_C) && loop_tail(s, RAD_I, 0, TFHE_BLOCK_BYTES, 0, TFHE_RADIX_BYTES) &&
         put_byte(s, OP_END);
}

/* radix_le (out, x, y): tfhe_radix_le with TFHE_RIN, TFHE_RCMP and
   TFHE_RACC as in, cmp and acc; RAD_I is the offset of block i - 1, and
   block 0 (offset 0) takes LE in place of MERGE (a select). */
static int part_tfhe_radix_le(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && i32_const(s, (TFHE_RADIX_BLOCKS - 1u) * TFHE_BLOCK_BYTES) &&
         op2(s, OP_LOCAL_TEE, RAD_I) && op2(s, OP_LOCAL_GET, RAD_B) && put_byte(s, OP_I32_ADD) &&
         add_locals(s, RAD_C, RAD_I) && tfhe_call(s, TFHE_BLOCK_PAIR) && i32_const(s, TFHE_RACC) &&
         i32_const(s, TFHE_RIN) && rlut(s, TFHE_LUT_CMP) && tfhe_call(s, TFHE_PBS) && loop_head(s) &&
         op2(s, OP_LOCAL_GET, RAD_I) && i32_const(s, TFHE_BLOCK_BYTES) && put_byte(s, OP_I32_SUB) &&
         op2(s, OP_LOCAL_SET, RAD_I) && add_locals(s, RAD_B, RAD_I) && add_locals(s, RAD_C, RAD_I) &&
         tfhe_call(s, TFHE_BLOCK_PAIR) && i32_const(s, TFHE_RCMP) && i32_const(s, TFHE_RIN) &&
         rlut(s, TFHE_LUT_CMP) && tfhe_call(s, TFHE_PBS) && i32_const(s, TFHE_RACC) && i32_const(s, TFHE_RCMP) && tfhe_call(s, TFHE_BLOCK_PAIR) &&
         i32_const(s, TFHE_RACC) && i32_const(s, TFHE_RIN) && rlut(s, TFHE_LUT_MERGE) && rlut(s, TFHE_LUT_LE) &&
         op2(s, OP_LOCAL_GET, RAD_I) && put_byte(s, OP_SELECT) && tfhe_call(s, TFHE_PBS) &&
         op2(s, OP_LOCAL_GET, RAD_I) && op2(s, OP_BR_IF, 0) && put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, RAD_A) &&
         i32_const(s, TFHE_BLOCK_WORDS) && tfhe_call(s, TFHE_ZERO) && op2(s, OP_LOCAL_GET, RAD_A) &&
         i32_const(s, TFHE_RACC) && tfhe_call(s, TFHE_BLOCK_ADD) && put_byte(s, OP_END);
}

/* radix_sum (out, xs, n): tfhe_radix_sum over N radixes at XS, one after
   the other; a propagation when i % 3 = 0 or at the last term. */
static int part_tfhe_radix_sum(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_locals(s, 1, 0) && op2(s, OP_LOCAL_GET, RAD_A) && i32_const(s, TFHE_RADIX_WORDS) &&
         tfhe_call(s, TFHE_ZERO) && op2(s, OP_LOCAL_GET, RAD_A) && op2(s, OP_LOCAL_GET, RAD_B) &&
         tfhe_call(s, TFHE_RADIX_ACC) && i32_const(s, 1) && op2(s, OP_LOCAL_TEE, RAD_I) &&
         op2(s, OP_LOCAL_GET, RAD_C) && put_byte(s, OP_I32_LT_U) && put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) &&
         loop_head(s) && op2(s, OP_LOCAL_GET, RAD_A) && op2(s, OP_LOCAL_GET, RAD_B) && op2(s, OP_LOCAL_GET, RAD_I) &&
         i32_const(s, TFHE_RADIX_BYTES) && put_byte(s, OP_I32_MUL) && put_byte(s, OP_I32_ADD) &&
         tfhe_call(s, TFHE_RADIX_ACC) && op2(s, OP_LOCAL_GET, RAD_I) && i32_const(s, 3) &&
         put_byte(s, OP_I32_REM_U) && put_byte(s, OP_I32_EQZ) && op2(s, OP_LOCAL_GET, RAD_I) && i32_const(s, 1) &&
         put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_GET, RAD_C) && put_byte(s, OP_I32_EQ) && put_byte(s, OP_I32_OR) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && op2(s, OP_LOCAL_GET, RAD_A) &&
         tfhe_call(s, TFHE_PROPAGATE) && put_byte(s, OP_END) && loop_tail(s, RAD_I, 0, 1, 1, RAD_C) &&
         put_byte(s, OP_END) && put_byte(s, OP_END);
}

/* The entries (the stream ABI of Q-S3-7; a wrong n traps): local 1 is h =
   8n, the block [M, the M words]. */
static int tfhe_entry_head(Sink *s, uint64_t n, uint64_t m) {
  return i64_locals(s, 1) && count_guard(s, n) && heap_local(s) && base_of(s, 1) && i64_const(s, m) &&
         memarg(s, OP_I64_STORE, 0);
}

/* Pushes h + 8, the address of the first output word. */
static int tfhe_out(Sink *s) {
  return base_of(s, 1) && i32_const(s, 8) && put_byte(s, OP_I32_ADD);
}

/* Calls F (A, B) on two i32 constants. */
static int tfhe_call2(Sink *s, uint32_t f, uint32_t a, uint32_t b) {
  return i32_const(s, a) && i32_const(s, b) && tfhe_call(s, f);
}

/* An entry of N input words and M output words that calls F (h + 8, 0). */
static int tfhe_entry_call(Sink *s, uint64_t n, uint64_t m, uint32_t f) {
  return tfhe_entry_head(s, n, m) && tfhe_out(s) && i32_const(s, 0) && tfhe_call(s, f) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* fft: [poly] -> [the bits of fft_forward (poly): re, then im]. */
static int part_tfhe_fft(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_call(s, TFHE_POLY_N, TFHE_POLY_N, TFHE_FORWARD);
}

/* ifft: [the bits of a TfheFourier: re, then im] -> [fft_backward_add into
   zeros]. */
static int part_tfhe_ifft(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_head(s, TFHE_POLY_N, TFHE_POLY_N) && tfhe_out(s) && i32_const(s, TFHE_POLY_N) &&
         tfhe_call(s, TFHE_ZERO) && tfhe_out(s) && i32_const(s, 0) && tfhe_call(s, TFHE_BACKWARD_ADD) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* polymul: [a, b] -> [tfhe_poly_mul_fft (a, b)], with FA, FB, ACC_F as fa,
   fb and acc. */
static int part_tfhe_polymul(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_head(s, 2u * TFHE_POLY_N, TFHE_POLY_N) && tfhe_call2(s, TFHE_FORWARD, TFHE_FA, 0) &&
         tfhe_call2(s, TFHE_FORWARD, TFHE_FB, 8u * TFHE_POLY_N) && tfhe_call2(s, TFHE_ZERO, TFHE_ACC_F, TFHE_POLY_N) &&
         i32_const(s, TFHE_ACC_F) && i32_const(s, TFHE_FA) && i32_const(s, TFHE_FB) &&
         i32_const(s, TFHE_FB + TFHE_HALF) && tfhe_call(s, TFHE_MUL_ADD) && tfhe_out(s) &&
         i32_const(s, TFHE_POLY_N) && tfhe_call(s, TFHE_ZERO) && tfhe_out(s) && i32_const(s, TFHE_ACC_F) &&
         tfhe_call(s, TFHE_BACKWARD_ADD) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* ks: [an LWE under the big key] -> [keyswitch]; ms: [an LWE under the
   small key] -> [modulus_switch]; se: [a GLWE, mask then body] ->
   [sample_extract]. The KSK is at TFHE_KSK (run-wasm.mjs `--load`). */
static int part_tfhe_ks(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_call(s, TFHE_BIG_N + 1u, TFHE_LWE_N + 1u, TFHE_KEYSWITCH);
}

static int part_tfhe_ms(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_call(s, TFHE_LWE_N + 1u, TFHE_LWE_N + 1u, TFHE_MODULUS_SWITCH);
}

static int part_tfhe_se(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_call(s, 2u * TFHE_POLY_N, TFHE_BIG_N + 1u, TFHE_SAMPLE_EXTRACT);
}

/* An entry of N input words and M output words that calls F (h + 8, 0,
   8 L0): the LUT comes after the first input of L0 words. */
static int tfhe_entry_lut(Sink *s, uint64_t n, uint64_t m, uint32_t l0, uint32_t f) {
  return tfhe_entry_head(s, n, m) && tfhe_out(s) && i32_const(s, 0) && i32_const(s, 8u * l0) && tfhe_call(s, f) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* br: [switched, lut] -> [blind_rotate: mask, then body]; pbs: [an LWE under
   the big key, lut] -> [tfhe_pbs]. The BSK is at TFHE_BSK (run-wasm.mjs
   `--load`). */
static int part_tfhe_br(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_lut(s, TFHE_LWE_N + 1u + TFHE_POLY_N, 2u * TFHE_POLY_N, TFHE_LWE_N + 1u, TFHE_BLIND_ROTATE);
}

static int part_tfhe_pbs(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_lut(s, TFHE_BIG_N + 1u + TFHE_POLY_N, TFHE_BIG_N + 1u, TFHE_BIG_N + 1u, TFHE_PBS);
}

/* S5 U3b, the radix entries (test module only; the U4 lowering calls the
   kernels): radd [x, y] -> [radix], rmul [bit, a] -> [radix], rle [x, y] ->
   [block], rsum4 [x1 .. x4] and rsum5 [x1 .. x5] -> [radix]. */
static int part_tfhe_radd(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_lut(s, 2u * TFHE_RADIX_WORDS, TFHE_RADIX_WORDS, TFHE_RADIX_WORDS, TFHE_RADIX_ADD);
}

static int part_tfhe_rmul(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_head(s, TFHE_BLOCK_WORDS + 1u, TFHE_RADIX_WORDS) && tfhe_out(s) && i32_const(s, 0) &&
         i32_const(s, TFHE_BLOCK_BYTES) && mem_at(s, OP_I64_LOAD, 0) && tfhe_call(s, TFHE_RADIX_SCALAR_MUL) &&
         op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

static int part_tfhe_rle(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_lut(s, 2u * TFHE_RADIX_WORDS, TFHE_BLOCK_WORDS, TFHE_RADIX_WORDS, TFHE_RADIX_LE);
}

/* An entry of N radixes that calls radix_sum (h + 8, 0, N). */
static int tfhe_entry_sum(Sink *s, uint32_t n) {
  return tfhe_entry_head(s, (uint64_t)n * TFHE_RADIX_WORDS, TFHE_RADIX_WORDS) && tfhe_out(s) && i32_const(s, 0) &&
         i32_const(s, n) && tfhe_call(s, TFHE_RADIX_SUM) && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

static int part_tfhe_rsum4(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_sum(s, 4);
}

static int part_tfhe_rsum5(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_sum(s, 5);
}

/* S5 U4b, the circuit entries of front/fhe.h at N 7 (test module only). The
   stream input is the radix inputs, the block inputs, then the parameters;
   the output is the out registers in order. The registers are at TFHE_FRADIX
   and TFHE_FBLOCK. */
static uint32_t fhe_addr(const FheCircuit *c, FheReg r) {
  switch (r.slot) {
  case FHE_RADIX_IN:
    return r.index * TFHE_RADIX_BYTES;
  case FHE_BLOCK_IN:
    return c->radix_ins * TFHE_RADIX_BYTES + r.index * TFHE_BLOCK_BYTES;
  case FHE_RADIX_REG:
    return TFHE_FRADIX + r.index * TFHE_RADIX_BYTES;
  case FHE_BLOCK_REG:
    return TFHE_FBLOCK + r.index * TFHE_BLOCK_BYTES;
  }
  return 0;
}

/* The byte offset of parameter P. */
static uint32_t fhe_param_at(const FheCircuit *c, uint64_t p) {
  return c->radix_ins * TFHE_RADIX_BYTES + c->block_ins * TFHE_BLOCK_BYTES + 8u * (uint32_t)p;
}

/* Pushes the clear V (i64). */
static int fhe_clear(Sink *s, const FheCircuit *c, FheClear v) {
  switch (v.kind) {
  case FHE_LIT:
    return i64_const(s, v.value);
  case FHE_PARAM:
    return i32_const(s, 0) && mem_at(s, OP_I64_LOAD, fhe_param_at(c, v.value));
  case FHE_NEG_PARAM:
    return i64_const(s, 0) && i32_const(s, 0) && mem_at(s, OP_I64_LOAD, fhe_param_at(c, v.value)) &&
           put_byte(s, OP_I64_SUB);
  }
  return 0;
}

/* Calls F (A, B, C) on three i32 constants. */
static int tfhe_call3(Sink *s, uint32_t f, uint32_t a, uint32_t b, uint32_t c) {
  return i32_const(s, a) && tfhe_call2(s, f, b, c);
}

/* The code of statement T: the U3b kernels on the registers. PAIR and BADD
   start from 0 + a (the memcpy of fhe_eval); the TFHE_BLOCK_PAIR kernel
   writes TFHE_RIN, so PAIR does not use it. The 7 circuits have no REFRESH
   (0: no entry). */
static int fhe_stmt(Sink *s, const FheCircuit *c, const FheStmt *t) {
  const uint32_t dst = fhe_addr(c, t->dst), a = fhe_addr(c, t->a), b = fhe_addr(c, t->b);
  switch (t->op) {
  case FHE_TRIVIAL:
    return i32_const(s, dst) && i32_const(s, TFHE_FONE) && fhe_clear(s, c, t->c) &&
           tfhe_call(s, TFHE_RADIX_SCALAR_MUL);
  case FHE_RMUL:
    return i32_const(s, dst) && i32_const(s, a) && fhe_clear(s, c, t->c) && tfhe_call(s, TFHE_RADIX_SCALAR_MUL);
  case FHE_RADD:
    return tfhe_call3(s, TFHE_RADIX_ADD, dst, a, b);
  case FHE_RSUM:
    return tfhe_call3(s, TFHE_RADIX_SUM, dst, a, t->count);
  case FHE_RLE:
    return tfhe_call3(s, TFHE_RADIX_LE, dst, a, b);
  case FHE_PAIR:
    return tfhe_call2(s, TFHE_ZERO, dst, TFHE_BLOCK_WORDS) && tfhe_call2(s, TFHE_BLOCK_ADD, dst, a) &&
           i32_const(s, dst) && i64_const(s, TFHE_MSG_MOD) && tfhe_call(s, TFHE_BLOCK_SCALE) &&
           tfhe_call2(s, TFHE_BLOCK_ADD, dst, b);
  case FHE_LUT:
    return tfhe_call3(s, TFHE_PBS, dst, a, TFHE_FLUT + 8u * TFHE_POLY_N * t->lut);
  case FHE_BADD:
    return tfhe_call2(s, TFHE_ZERO, dst, TFHE_BLOCK_WORDS) && tfhe_call2(s, TFHE_BLOCK_ADD, dst, a) &&
           tfhe_call2(s, TFHE_BLOCK_ADD, dst, b);
  case FHE_REFRESH:
    return 0;
  }
  return 0;
}

static int fhe_is_radix(FheReg r) {
  return r.slot == FHE_RADIX_IN || r.slot == FHE_RADIX_REG;
}

/* Pushes h + 8 + O. */
static int fhe_out_at(Sink *s, uint32_t o) {
  return tfhe_out(s) && i32_const(s, o) && put_byte(s, OP_I32_ADD);
}

/* An entry of circuit KIND at N 7: the statements in order, then each out
   register into the output (zero, then add). 0 when the build fails. */
static int tfhe_entry_fhe(Sink *s, FheKind kind) {
  static FheCircuit c;
  uint64_t n, m = 0;
  uint32_t o = 0;
  unsigned i;
  int ok;
  if (!fhe_build(&c, kind, 7)) return 0;
  n = (uint64_t)c.radix_ins * TFHE_RADIX_WORDS + (uint64_t)c.block_ins * TFHE_BLOCK_WORDS + c.params;
  for (i = 0; i < c.outs; i++) m += fhe_is_radix(c.out[i]) ? TFHE_RADIX_WORDS : TFHE_BLOCK_WORDS;
  ok = tfhe_entry_head(s, n, m);
  for (i = 0; i < c.stmts && ok; i++) ok = fhe_stmt(s, &c, &c.stmt[i]);
  for (i = 0; i < c.outs && ok; i++) {
    const int radix = fhe_is_radix(c.out[i]);
    ok = fhe_out_at(s, o) && i32_const(s, radix ? TFHE_RADIX_WORDS : TFHE_BLOCK_WORDS) && tfhe_call(s, TFHE_ZERO) &&
         fhe_out_at(s, o) && i32_const(s, fhe_addr(&c, c.out[i])) &&
         tfhe_call(s, radix ? TFHE_RADIX_ACC : TFHE_BLOCK_ADD);
    o += radix ? TFHE_RADIX_BYTES : TFHE_BLOCK_BYTES;
  }
  return ok && op2(s, OP_LOCAL_GET, 1) && put_byte(s, OP_END);
}

/* S8 U5 k3d: the compare of the settle check: local 10 words at local 17
   (the out words) against the words at local 18 (r_3); a different word
   gives NODE_ERR_FHE. Local 10 is above 0. */
static int node_fhe_cmp(Sink *s) {
  return loop_head(s) && base_of(s, 17) && memarg(s, OP_I64_LOAD, 0) && base_of(s, 18) &&
         memarg(s, OP_I64_LOAD, 0) && put_byte(s, OP_I64_NE) && node_fhe_refuse(s, NODE_ERR_FHE) &&
         let_const(s, 17, 17, OP_I64_ADD, 8) && let_const(s, 18, 18, OP_I64_ADD, 8) &&
         let_const(s, 10, 10, OP_I64_SUB, 1) && op2(s, OP_LOCAL_GET, 10) && i64_const(s, 0) &&
         put_byte(s, OP_I64_NE) && op2(s, OP_BR_IF, 0) && put_byte(s, OP_END);
}

/* S8 U5 k3d (Q-S8-36 RULED (a), Q-S8-37 RULED (a)): the settle check of
   node_check after the last entry. The settle entry (TFHE_ENTRY_SETTLE, D383:
   n input words at address 0, a wrong n traps, the out block [M, the M
   words] at h = 8n) gets the first n words of r_1 (the D334 map of stage 3:
   one block input, no radix input, no param). In this order: m_1 below n or
   m_3 other than M gives NODE_ERR_FHE; r_3 below the end 8 (n + 1 + M) of
   the settle writes gives NODE_ERR_HEAP (the writes would hit r_3; when r_3
   is above the end, the end is below z, so below OUT); the copy of the n
   words to address 0 (ascending, the target is below the source), the call,
   then an out word other than its r_3 word gives NODE_ERR_FHE. Each refusal
   stores the index NODE_FHE_STAGE; the digest at out + 8 stays h_n. The
   server keys are at KEY_BASE_G (the check entry sets the default). */
static int node_fhe_settle(Sink *s) {
  static FheCircuit c;
  uint64_t n, m = 0;
  unsigned i;
  if (!fhe_build(&c, FHE_SETTLE, 7)) return 0;
  n = (uint64_t)c.radix_ins * TFHE_RADIX_WORDS + (uint64_t)c.block_ins * TFHE_BLOCK_WORDS + c.params;
  for (i = 0; i < c.outs; i++) m += fhe_is_radix(c.out[i]) ? TFHE_RADIX_WORDS : TFHE_BLOCK_WORDS;
  return c.radix_ins == 0 && c.block_ins == 1 && c.params == 0 && op2(s, OP_LOCAL_GET, 22) && i64_const(s, n) &&
         put_byte(s, OP_I64_LT_U) && op2(s, OP_LOCAL_GET, 24) && i64_const(s, m) && put_byte(s, OP_I64_NE) &&
         put_byte(s, OP_I32_OR) && node_fhe_refuse(s, NODE_ERR_FHE) && op2(s, OP_LOCAL_GET, 23) &&
         i64_const(s, 8u * (n + 1u + m)) && put_byte(s, OP_I64_LT_U) && node_fhe_refuse(s, NODE_ERR_HEAP) &&
         i64_const(s, 0) && op2(s, OP_LOCAL_SET, 17) && op2(s, OP_LOCAL_GET, 21) && op2(s, OP_LOCAL_SET, 18) &&
         i64_const(s, n) && op2(s, OP_LOCAL_SET, 10) && node_copy(s, 17, 18, 10) && i64_const(s, n) &&
         op2(s, OP_CALL, NODE_ALL + TFHE_ENTRY_SETTLE) && i64_const(s, 8) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_SET, 17) && op2(s, OP_LOCAL_GET, 23) && op2(s, OP_LOCAL_SET, 18) && i64_const(s, m) &&
         op2(s, OP_LOCAL_SET, 10) && node_fhe_cmp(s);
}

static int part_tfhe_tally4(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_TALLY4);
}

static int part_tfhe_tally3(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_TALLY3);
}

static int part_tfhe_theta(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_THETA);
}

static int part_tfhe_settle(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_SETTLE);
}

static int part_tfhe_credit(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_CREDIT);
}

static int part_tfhe_withdraw(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_WITHDRAW);
}

static int part_tfhe_amd(Sink *s, const void *arg) {
  (void)arg;
  return tfhe_entry_fhe(s, FHE_AMD);
}

/* S5 U5c: expand [mask 2048, body, j] -> [the LWE of tfhe_pke_expand]:
   out[i] = mask[(i - j) mod N], negated when i < j; out[N] = body. Its own
   loop, not TFHE_MONOMIAL. The locals after n: h (i64), i and j (i32). */
enum { EX_H = 1, EX_I, EX_J };

/* Pushes mask[(i - j) mod N]. */
static int expand_load(Sink *s) {
  return op2(s, OP_LOCAL_GET, EX_I) && op2(s, OP_LOCAL_GET, EX_J) && put_byte(s, OP_I32_SUB) &&
         i32_const(s, TFHE_POLY_N - 1u) && put_byte(s, OP_I32_AND) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) &&
         mem_at(s, OP_I64_LOAD, 0);
}

static int part_tfhe_expand(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 2) && put_uleb(s, 1) && put_byte(s, TYPE_I64) && put_uleb(s, 2) && put_byte(s, TYPE_I32) &&
         count_guard(s, TFHE_POLY_N + 2u) && heap_local(s) && base_of(s, EX_H) && i64_const(s, TFHE_BIG_N + 1u) &&
         memarg(s, OP_I64_STORE, 0) && i32_const(s, 0) && mem_at(s, OP_I64_LOAD, 8u * (TFHE_POLY_N + 1u)) &&
         put_byte(s, OP_I32_WRAP_I64) && op2(s, OP_LOCAL_SET, EX_J) && i32_const(s, 0) &&
         op2(s, OP_LOCAL_SET, EX_I) && loop_head(s) && tfhe_out(s) && op2(s, OP_LOCAL_GET, EX_I) &&
         i32_const(s, 3) && put_byte(s, OP_I32_SHL) && put_byte(s, OP_I32_ADD) && i64_const(s, 0) &&
         expand_load(s) && put_byte(s, OP_I64_SUB) && expand_load(s) && op2(s, OP_LOCAL_GET, EX_I) &&
         op2(s, OP_LOCAL_GET, EX_J) && put_byte(s, OP_I32_LT_U) && put_byte(s, OP_SELECT) &&
         mem_at(s, OP_I64_STORE, 0) && loop_tail(s, EX_I, 0, 1, 0, TFHE_POLY_N) && tfhe_out(s) &&
         i32_const(s, 0) && mem_at(s, OP_I64_LOAD, 8u * TFHE_POLY_N) && mem_at(s, OP_I64_STORE, 8u * TFHE_POLY_N) &&
         op2(s, OP_LOCAL_GET, EX_H) && put_byte(s, OP_END);
}

/* Types: 0 (i32, i32) -> (), 1 (i32 x 4) -> (), 2 (f64) -> i64, 3 the
   entries (i64) -> i64, 4 (i64 x 4) -> (), 5 (i32 x 3) -> (); S5 U3b: 6
   (i32, i64) -> (), 7 (i32, i32, i64) -> (), 8 (i32) -> (). */
static const unsigned char tfhe_test_types[TFHE_FUNCS] = {0, 0, 0, 1, 0, 2, 0, 4, 5, 0, 0, 0, 5, 5, 5, 0, 0, 6, 0,
                                                          8, 5, 7, 5, 5, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3, 3,
                                                          3, 3, 3, 3, 3, 3, 3, 3};

/* A func type of N32 i32 params, then one i64 param, no result. */
static int i32_i64_func(Sink *s, unsigned n32) {
  unsigned k;
  int ok = put_byte(s, TYPE_FUNC) && put_uleb(s, n32 + 1u);
  for (k = 0; k < n32 && ok; k++) ok = put_byte(s, TYPE_I32);
  return ok && put_byte(s, TYPE_I64) && put_uleb(s, 0);
}

/* S8 U5 k3b (S8-NOTES D369, Q-S8-33 RULED (a)): the count-free bodies of
   the TFHE type, function and code vectors, for the TFHE test module and
   the node module. The part_tfhe_* parts write the count, then the body. */
enum { TFHE_TYPES = 9 };

static int tfhe_types_body(Sink *s) {
  return typed_func(s, 2, TYPE_I32, 0) && typed_func(s, 4, TYPE_I32, 0) && typed_func(s, 1, TYPE_F64, 1) &&
         typed_func(s, 1, TYPE_I64, 1) && typed_func(s, 4, TYPE_I64, 0) && typed_func(s, 3, TYPE_I32, 0) &&
         i32_i64_func(s, 1) && i32_i64_func(s, 2) && typed_func(s, 1, TYPE_I32, 0);
}

static int part_tfhe_types(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, TFHE_TYPES) && tfhe_types_body(s);
}

static int tfhe_functions_body(Sink *s) {
  size_t i;
  int ok = 1;
  for (i = 0; i < TFHE_FUNCS && ok; i++) ok = put_uleb(s, (uint64_t)s->tbase + tfhe_test_types[i]);
  return ok;
}

static int part_tfhe_functions(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, TFHE_FUNCS) && tfhe_functions_body(s);
}

static int part_tfhe_memory(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 1) && put_byte(s, 1) && put_uleb(s, TFHE_PAGES) && put_uleb(s, WASM_MAX_PAGES);
}

static int part_tfhe_exports(Sink *s, const void *arg) {
  static const char *const names[TFHE_ENTRIES] = {"fft", "ifft", "polymul", "ks", "ms", "se", "br", "pbs", "radd", "rmul", "rle", "rsum4", "rsum5",
                                                  "tally4", "tally3", "theta", "settle", "credit", "withdraw", "amd",
                                                  "expand"};
  unsigned i;
  int ok = put_uleb(s, TFHE_ENTRIES + 1u);
  (void)arg;
  for (i = 0; i < TFHE_ENTRIES && ok; i++)
    ok = put_name(s, names[i]) && put_byte(s, 0) && put_uleb(s, TFHE_ENTRY_FFT + i);
  return ok && put_name(s, "memory") && put_byte(s, 2) && put_uleb(s, 0);
}

static int tfhe_code_body(Sink *s) {
  static const Part parts[TFHE_FUNCS] = {
    part_tfhe_dif,         part_tfhe_dit_inverse, part_tfhe_forward,        part_tfhe_mul_add,
    part_tfhe_backward_add, part_tfhe_from_double, part_tfhe_zero,          part_tfhe_decompose,
    part_tfhe_monomial,    part_tfhe_sample_extract, part_tfhe_keyswitch,   part_tfhe_modulus_switch,
    part_tfhe_cmux,        part_tfhe_blind_rotate, part_tfhe_bootstrap,
    part_tfhe_block_add,   part_tfhe_radix_acc,   part_tfhe_block_scale,    part_tfhe_block_pair,
    part_tfhe_propagate,   part_tfhe_radix_add,   part_tfhe_radix_scalar_mul, part_tfhe_radix_le,
    part_tfhe_radix_sum,
    part_tfhe_fft,         part_tfhe_ifft,        part_tfhe_polymul,        part_tfhe_ks,
    part_tfhe_ms,          part_tfhe_se,          part_tfhe_br,          part_tfhe_pbs,
    part_tfhe_radd,        part_tfhe_rmul,        part_tfhe_rle,            part_tfhe_rsum4,
    part_tfhe_rsum5,       part_tfhe_tally4,      part_tfhe_tally3,         part_tfhe_theta,
    part_tfhe_settle,      part_tfhe_credit,      part_tfhe_withdraw,       part_tfhe_amd,
    part_tfhe_expand};
  size_t i;
  int ok = 1;
  for (i = 0; i < TFHE_FUNCS && ok; i++) ok = sized(s, parts[i], NULL);
  return ok;
}

static int part_tfhe_code(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, TFHE_FUNCS) && tfhe_code_body(s);
}

/* Writes the N words of V, each low byte first. */
static int put_u64s(Sink *s, const uint64_t *v, size_t n) {
  size_t i;
  unsigned k;
  int ok = 1;
  for (i = 0; i < n && ok; i++) {
    for (k = 0; k < 8 && ok; k++) ok = put_byte(s, (unsigned)(v[i] >> (8u * k)) & 0xFFu);
  }
  return ok;
}

/* Four active segments: the tables of tfhe_fft_init at TFHE_BASE in the
   TfheFft order, then (S5 U3b) the LUTs of tfhe_radix_luts at TFHE_RLUT, then
   (S5 U4b) the LUTs of fhe_luts at TFHE_FLUT and the body word of the trivial
   block of 1 at TFHE_FONE. */
static int part_tfhe_data(Sink *s, const void *arg) {
  static TfheRadixLuts l;
  static FheLuts fl;
  const uint64_t one = tfhe_encode(1);
  const TfheFft *f = arg;
  tfhe_radix_luts(&l);
  fhe_luts(&fl);
  return put_uleb(s, 4) && put_uleb(s, 0) && i32_const(s, TFHE_BASE) && put_byte(s, OP_END) &&
         put_uleb(s, sizeof f->twist_re + sizeof f->twist_im + sizeof f->root_re + sizeof f->root_im) &&
         put_doubles(s, f->twist_re, TFHE_FFT_M) && put_doubles(s, f->twist_im, TFHE_FFT_M) &&
         put_doubles(s, f->root_re, TFHE_FFT_M / 2) && put_doubles(s, f->root_im, TFHE_FFT_M / 2) &&
         put_uleb(s, 0) && i32_const(s, TFHE_RLUT) && put_byte(s, OP_END) && put_uleb(s, sizeof l.lut) &&
         put_u64s(s, l.lut[0], (size_t)TFHE_LUTS * TFHE_POLY_N) && put_uleb(s, 0) && i32_const(s, TFHE_FLUT) &&
         put_byte(s, OP_END) && put_uleb(s, sizeof fl.lut) && put_u64s(s, fl.lut[0], (size_t)FHE_LUTS * TFHE_POLY_N) &&
         put_uleb(s, 0) && i32_const(s, TFHE_FONE + 8 * TFHE_BIG_N) && put_byte(s, OP_END) &&
         put_uleb(s, sizeof one) && put_u64s(s, &one, 1);
}

/* S8 U5 5c1 (D350): the globals of the TFHE test module: global 0 = the i64
   heap word of part_global (no TFHE kernel reads it), global 1 = KEY_BASE_G. */
static int part_tfhe_global(Sink *s, const void *arg) {
  int node = arg != NULL;
  return put_uleb(s, node ? 3 : 2) &&
         put_byte(s, TYPE_I64) && put_byte(s, 1) && i64_const(s, 0) && put_byte(s, OP_END) &&
         put_byte(s, TYPE_I32) && put_byte(s, 1) && i32_const(s, WASM_TFHE_KSK) && put_byte(s, OP_END) &&
         (!node || (put_byte(s, TYPE_I64) && put_byte(s, 1) && i64_const(s, 0) && put_byte(s, OP_END)));
}

/* S8 U5 k3b (S8-NOTES D369, Q-S8-33 RULED (a) (a)): the node module holds
   the TFHE parts after its own parts: the TFHE_TYPES types after the node
   types (type base NODE_TYPES + 5), the TFHE_FUNCS functions and their code
   after NODE_CHECK_KEY (function base NODE_ALL, no imports), the TFHE data,
   and the memory of part_tfhe_memory (the minimum covers TFHE_BASE ..
   TFHE_FHE_END, the keys too). The globals are part_tfhe_global (5c2a:
   global 1 = KEY_BASE_G, global 2 = NODE_REGISTRY_G). These
   node parts are below the TFHE parts for TFHE_FUNCS and the bodies. */
static int part_node_types(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, NODE_TYPES + 5u + TFHE_TYPES) && kernel_types(s) && lig_types(s) && func_type(s, 4, 1) &&
         func_type(s, 2, 1) && func_type(s, 1, 1) && func_type(s, 5, 1) && func_type(s, 7, 1) &&
         tfhe_types_body(s);
}

static int part_node_functions(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, NODE_ALL + TFHE_FUNCS) && kernel_functions(s, 0) && lig_functions(s, KERNEL_TYPES) &&
         put_uleb(s, NODE_TYPES) && put_uleb(s, NODE_TYPES + 1u) && put_uleb(s, NODE_TYPES + 2u) &&
         put_uleb(s, NODE_TYPES + 2u) && put_uleb(s, NODE_TYPES + 3u) && put_uleb(s, NODE_TYPES + 1u) &&
         put_uleb(s, NODE_TYPES) && put_uleb(s, NODE_TYPES + 4u) && tfhe_functions_body(s);
}

static int part_node_code(Sink *s, const void *arg) {
  static const uint32_t kernel = NODE_KERNEL;
  static const uint32_t lig = NODE_LIG;
  (void)arg;
  return put_uleb(s, NODE_ALL + TFHE_FUNCS) && kernel_code(s, &kernel) && lig_code(s, &lig) &&
         sized(s, part_node_hash, NULL) && sized(s, part_node_step, NULL) && sized(s, part_node_chain_zero, NULL) &&
         sized(s, part_node_chain_step, NULL) && sized(s, part_node_check, NULL) &&
         sized(s, part_node_chain_check, NULL) && sized(s, part_node_frame, NULL) &&
         sized(s, part_node_check_key, NULL) && tfhe_code_body(s);
}

int wasm_write_node(FILE *out, FILE *err) {
  Sink s = {out, 0, err, NODE_ALL, NODE_TYPES + 5u};
  TfheFft f;
  size_t i;
  int ok = 1;
  tfhe_fft_init(&f);
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_node_types, NULL) &&
       section(&s, SECTION_FUNCTION, part_node_functions, NULL) &&
       section(&s, SECTION_MEMORY, part_tfhe_memory, NULL) && section(&s, SECTION_GLOBAL, part_tfhe_global, &f) &&
       section(&s, SECTION_EXPORT, part_node_exports, NULL) && section(&s, SECTION_CODE, part_node_code, NULL) &&
       section(&s, SECTION_DATA, part_tfhe_data, &f);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm node module\n", err);
  return ok;
}

int wasm_write_tfhe_test(FILE *out, FILE *err) {
  Sink s = {out, 0, err, 0, 0};
  TfheFft f;
  size_t i;
  int ok = 1;
  tfhe_fft_init(&f);
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_tfhe_types, NULL) &&
       section(&s, SECTION_FUNCTION, part_tfhe_functions, NULL) && section(&s, SECTION_MEMORY, part_tfhe_memory, NULL) &&
       section(&s, SECTION_GLOBAL, part_tfhe_global, NULL) &&
       section(&s, SECTION_EXPORT, part_tfhe_exports, NULL) && section(&s, SECTION_CODE, part_tfhe_code, NULL) &&
       section(&s, SECTION_DATA, part_tfhe_data, &f);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm tfhe module\n", err);
  return ok;
}

/* S5 U5c: the TFHE client module (build/tfhe-client.wasm): the public-key
   ballot encryption of tfhe_pke_encrypt, with no server keys. Wasm has no
   imports: the host gives the 32 seed bytes as 4 words (the low byte
   first), and the Wasm DRBG copies tfhe_drbg_bytes byte for byte with the
   SHA-512 kernel (block c = the SHA-512 of the seed and of c as 8 bytes,
   little endian). Memory: the stream input and the output block below
   CLIENT_DIN; then the DRBG input (its last word is the counter), the used
   count, the block and the SHA-512 scratch; then rev(r) and c. S7 U7
   (D141): then the saved vote tail, the Poseidon2 scratch, digest and pair
   words, and the vote or motion output block at CLIENT_VOUT. */
enum {
  CLIENT_K = TFHE_PLAIN,
  CLIENT_PK_A = 8 * 4,
  CLIENT_PK_B = CLIENT_PK_A + 8 * TFHE_POLY_N,
  CLIENT_M = CLIENT_PK_B + 8 * TFHE_POLY_N,
  CLIENT_IN = 4 + 2 * TFHE_POLY_N + CLIENT_K,
  CLIENT_OUT = TFHE_POLY_N + CLIENT_K,
  CLIENT_DIN = 0x10000,
  CLIENT_COUNTER = CLIENT_DIN + TFHE_SEED_BYTES,
  CLIENT_USED = CLIENT_COUNTER + 8,
  CLIENT_BLOCK = CLIENT_DIN + 0x40,
  CLIENT_SCRATCH = CLIENT_DIN + 0x80,
  CLIENT_REV = CLIENT_DIN + 0x1000,
  CLIENT_C = CLIENT_REV + 8 * TFHE_POLY_N,
  CLIENT_VTAIL = CLIENT_C + 8 * TFHE_POLY_N,
  CLIENT_P2S = CLIENT_VTAIL + 0x400,
  CLIENT_P2D = CLIENT_P2S + 0x200,
  CLIENT_P2W = CLIENT_P2D + 0x80,
  CLIENT_VOUT = CLIENT_VTAIL + 0x1000,
  CLIENT_VOTE_IN = CLIENT_IN + 8 + 64,
  CLIENT_VOTE_OUT = 4256,
  CLIENT_MOTION_IN = 74,
  CLIENT_MOTION_OUT = 82,
  CLIENT_PAGES = (CLIENT_VOUT + 8 * (CLIENT_VOTE_OUT + 1) + 0xFFFF) / 0x10000
};

/* S7 U7 (D141): the Poseidon2 kernel K + 0 .. K + 4 at K = CLIENT_P2 (no
   merkle), then the vote and motion entries. No S5 index moves. */
enum {
  CLIENT_SHA512,
  CLIENT_DRBG_BYTES,
  CLIENT_TUNIFORM,
  CLIENT_POLY,
  CLIENT_ENTRY_PKENC,
  CLIENT_P2,
  CLIENT_ENTRY_VOTE = CLIENT_P2 + KERNEL_MERKLE,
  CLIENT_ENTRY_MOTION,
  CLIENT_FUNCS
};

/* Types: 0 (i32 x 3) -> (), 1 (i32) -> i64, 2 (i64 x 4) -> (), 3 the entry
   (i64) -> i64; then the kernel types 4 reduce (i64 x 10) -> (), 5 mul and
   add (i64 x 3) -> (), 6 permute (i64 x 2) -> (), 7 hash (i64 x 5) -> (). */
static const unsigned char client_types[CLIENT_FUNCS] = {2, 1, 1, 0, 3, 4, 5, 5, 6, 7, 3, 3};

/* drbg_bytes (n) -> i64, n in 1 .. 8: the next N DRBG bytes, the first in
   the low byte, as tfhe_drbg_bytes (a new block when 64 bytes are used). */
enum { CD_N, CD_I, CD_W, CD_USED };

static int part_client_drbg_bytes(Sink *s, const void *arg) {
  (void)arg;
  return typed_locals(s, 1, 2, TYPE_I64) && loop_head(s) && i32_const(s, 0) && mem_at(s, OP_I64_LOAD, CLIENT_USED) &&
         op2(s, OP_LOCAL_TEE, CD_USED) && i64_const(s, SHA512_BYTES) && put_byte(s, OP_I64_EQ) &&
         put_byte(s, OP_IF) && put_byte(s, TYPE_EMPTY) && i64_const(s, CLIENT_DIN) &&
         i64_const(s, TFHE_SEED_BYTES + 8) && i64_const(s, CLIENT_BLOCK) && i64_const(s, CLIENT_SCRATCH) &&
         op2(s, OP_CALL, CLIENT_SHA512) && i32_const(s, 0) && i32_const(s, 0) &&
         mem_at(s, OP_I64_LOAD, CLIENT_COUNTER) && i64_const(s, 1) && put_byte(s, OP_I64_ADD) &&
         mem_at(s, OP_I64_STORE, CLIENT_COUNTER) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, CD_USED) &&
         put_byte(s, OP_END) && op2(s, OP_LOCAL_GET, CD_W) && op2(s, OP_LOCAL_GET, CD_USED) &&
         put_byte(s, OP_I32_WRAP_I64) && put_byte(s, OP_I64_LOAD8_U) && put_uleb(s, 0) && put_uleb(s, CLIENT_BLOCK) &&
         op2(s, OP_LOCAL_GET, CD_I) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_OR) &&
         op2(s, OP_LOCAL_SET, CD_W) && i32_const(s, 0) && op2(s, OP_LOCAL_GET, CD_USED) && i64_const(s, 1) &&
         put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, CLIENT_USED) && loop_tail(s, CD_I, 0, 1, 1, CD_N) &&
         op2(s, OP_LOCAL_GET, CD_W) && put_byte(s, OP_END);
}

/* tuniform (bound_log) -> i64, as tfhe_tuniform: (bound_log + 9) / 8 bytes
   masked to bound_log + 2 bits, then r / 2 + (r and 1) - 2^bound_log. */
enum { CT_LOG, CT_R };

static int part_client_tuniform(Sink *s, const void *arg) {
  (void)arg;
  return typed_locals(s, 0, 1, TYPE_I64) && op2(s, OP_LOCAL_GET, CT_LOG) && i32_const(s, 9) &&
         put_byte(s, OP_I32_ADD) && i32_const(s, 3) && put_byte(s, OP_I32_SHR_U) &&
         op2(s, OP_CALL, CLIENT_DRBG_BYTES) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, CT_LOG) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && i64_const(s, 2) && put_byte(s, OP_I64_ADD) && put_byte(s, OP_I64_SHL) &&
         i64_const(s, 1) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_I64_AND) && op2(s, OP_LOCAL_TEE, CT_R) &&
         i64_const(s, 1) && put_byte(s, OP_I64_SHR_U) && op2(s, OP_LOCAL_GET, CT_R) && i64_const(s, 1) &&
         put_byte(s, OP_I64_AND) && put_byte(s, OP_I64_ADD) && i64_const(s, 1) && op2(s, OP_LOCAL_GET, CT_LOG) &&
         put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_SHL) && put_byte(s, OP_I64_SUB) && put_byte(s, OP_END);
}

/* poly (out, a, b), i32 byte addresses: the exact negacyclic product of
   tfhe_poly_mul_exact (schoolbook, i64 wrapping): out[k] = the sum over i
   of a[i] b[k - i], with b[k - i + N] subtracted for i > k. */
enum { CP_OUT, CP_A, CP_B, CP_K, CP_I, CP_ACC, CP_T };

static int part_client_poly(Sink *s, const void *arg) {
  (void)arg;
  return typed_locals(s, 2, 2, TYPE_I64) && loop_head(s) && i64_const(s, 0) && op2(s, OP_LOCAL_SET, CP_ACC) &&
         i32_const(s, 0) && op2(s, OP_LOCAL_SET, CP_I) && loop_head(s) && word_at(s, CP_A, CP_I) &&
         mem_at(s, OP_I64_LOAD, 0) && op2(s, OP_LOCAL_GET, CP_B) && op2(s, OP_LOCAL_GET, CP_K) &&
         op2(s, OP_LOCAL_GET, CP_I) && put_byte(s, OP_I32_SUB) && i32_const(s, TFHE_POLY_N - 1u) &&
         put_byte(s, OP_I32_AND) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) && put_byte(s, OP_I32_ADD) &&
         mem_at(s, OP_I64_LOAD, 0) && put_byte(s, OP_I64_MUL) && op2(s, OP_LOCAL_SET, CP_T) &&
         op2(s, OP_LOCAL_GET, CP_ACC) && op2(s, OP_LOCAL_GET, CP_T) && put_byte(s, OP_I64_SUB) &&
         op2(s, OP_LOCAL_GET, CP_ACC) && op2(s, OP_LOCAL_GET, CP_T) && put_byte(s, OP_I64_ADD) &&
         op2(s, OP_LOCAL_GET, CP_K) && op2(s, OP_LOCAL_GET, CP_I) && put_byte(s, OP_I32_LT_U) &&
         put_byte(s, OP_SELECT) && op2(s, OP_LOCAL_SET, CP_ACC) && loop_tail(s, CP_I, 0, 1, 0, TFHE_POLY_N) &&
         word_at(s, CP_OUT, CP_K) && op2(s, OP_LOCAL_GET, CP_ACC) && mem_at(s, OP_I64_STORE, 0) &&
         loop_tail(s, CP_K, 0, 1, 0, TFHE_POLY_N) && put_byte(s, OP_END);
}

/* pkenc [seed 4, pk_a 2048, pk_b 2048, m 16] -> [mask 2048, body 16], as
   tfhe_pke_encrypt from a fresh DRBG: r (one byte a bit, stored reversed),
   mask = pk_a rev(r) + e1, c = pk_b rev(r), body_j = c[N - 1 - j] + e2_j +
   m_j 2^59. The locals after n: h (i64), j and an address (i32). */
enum { CE_H = 1, CE_J, CE_AT };

/* j := 0, then a loop head. */
static int client_loop(Sink *s) {
  return i32_const(s, 0) && op2(s, OP_LOCAL_SET, CE_J) && loop_head(s);
}

/* Pushes the byte offset 8 j. */
static int client_j8(Sink *s) {
  return op2(s, OP_LOCAL_GET, CE_J) && i32_const(s, 3) && put_byte(s, OP_I32_SHL);
}

/* The locals of an entry after n: h (i64), j and an address (i32). */
static int client_locals(Sink *s) {
  return put_uleb(s, 2) && put_uleb(s, 1) && put_byte(s, TYPE_I64) && put_uleb(s, 2) && put_byte(s, TYPE_I32);
}

/* A fresh DRBG from the 4 seed words at byte 0: the seed to CLIENT_DIN,
   counter 0, used 64 (the next draw makes block 0). */
static int client_drbg_reset(Sink *s) {
  unsigned w;
  int ok = 1;
  for (w = 0; w < TFHE_SEED_BYTES / 8u && ok; w++)
    ok = i32_const(s, 0) && i32_const(s, 0) && mem_at(s, OP_I64_LOAD, 8u * w) &&
         mem_at(s, OP_I64_STORE, CLIENT_DIN + 8u * w);
  return ok && i32_const(s, 0) && i64_const(s, 0) && mem_at(s, OP_I64_STORE, CLIENT_COUNTER) && i32_const(s, 0) &&
         i64_const(s, SHA512_BYTES) && mem_at(s, OP_I64_STORE, CLIENT_USED);
}

static int part_client_pkenc(Sink *s, const void *arg) {
  (void)arg;
  return client_locals(s) && count_guard(s, CLIENT_IN) && heap_local(s) && base_of(s, CE_H) &&
         i64_const(s, CLIENT_OUT) && memarg(s, OP_I64_STORE, 0) && client_drbg_reset(s) && client_loop(s) &&
         i32_const(s, CLIENT_REV + 8u * (TFHE_POLY_N - 1u)) && client_j8(s) && put_byte(s, OP_I32_SUB) &&
         i32_const(s, 1) && op2(s, OP_CALL, CLIENT_DRBG_BYTES) && i64_const(s, 1) && put_byte(s, OP_I64_AND) &&
         mem_at(s, OP_I64_STORE, 0) && loop_tail(s, CE_J, 0, 1, 0, TFHE_POLY_N) && tfhe_out(s) &&
         i32_const(s, CLIENT_PK_A) && i32_const(s, CLIENT_REV) && op2(s, OP_CALL, CLIENT_POLY) && client_loop(s) &&
         tfhe_out(s) && client_j8(s) && put_byte(s, OP_I32_ADD) && op2(s, OP_LOCAL_TEE, CE_AT) &&
         op2(s, OP_LOCAL_GET, CE_AT) && mem_at(s, OP_I64_LOAD, 0) && i32_const(s, TFHE_PKE_NOISE) &&
         op2(s, OP_CALL, CLIENT_TUNIFORM) && put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, 0) &&
         loop_tail(s, CE_J, 0, 1, 0, TFHE_POLY_N) && i32_const(s, CLIENT_C) && i32_const(s, CLIENT_PK_B) &&
         i32_const(s, CLIENT_REV) && op2(s, OP_CALL, CLIENT_POLY) && client_loop(s) && tfhe_out(s) && client_j8(s) &&
         put_byte(s, OP_I32_ADD) && i32_const(s, CLIENT_C + 8u * (TFHE_POLY_N - 1u)) && client_j8(s) &&
         put_byte(s, OP_I32_SUB) && mem_at(s, OP_I64_LOAD, 0) && i32_const(s, TFHE_PKE_NOISE) &&
         op2(s, OP_CALL, CLIENT_TUNIFORM) && put_byte(s, OP_I64_ADD) && client_j8(s) &&
         mem_at(s, OP_I64_LOAD, CLIENT_M) && i64_const(s, TFHE_DELTA_LOG) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_ADD) && mem_at(s, OP_I64_STORE, 8u * TFHE_POLY_N) &&
         loop_tail(s, CE_J, 0, 1, 0, CLIENT_K) && op2(s, OP_LOCAL_GET, CE_H) && put_byte(s, OP_END);
}

/* S7 U7 (D139 to D141): the vote and motion witness entries. */

/* The byte address of data word I of the output block (word 0 is the
   count). */
static uint32_t client_out(uint32_t i) {
  return CLIENT_VOUT + 8u * (1u + i);
}

/* Copies N words from SRC to DST (byte addresses), with the loop local j. */
static int client_copy(Sink *s, uint32_t dst, uint32_t src, uint32_t n) {
  return client_loop(s) && client_j8(s) && client_j8(s) && mem_at(s, OP_I64_LOAD, src) &&
         mem_at(s, OP_I64_STORE, dst) && loop_tail(s, CE_J, 0, 1, 0, n);
}

/* Word 0 of the output block: its count N. */
static int client_head(Sink *s, uint64_t n) {
  return i32_const(s, 0) && i64_const(s, n) && mem_at(s, OP_I64_STORE, CLIENT_VOUT);
}

/* N tuniform(TFHE_PKE_NOISE) draws to the words at AT. */
static int client_noise(Sink *s, uint32_t at, uint32_t n) {
  return client_loop(s) && client_j8(s) && i32_const(s, TFHE_PKE_NOISE) && op2(s, OP_CALL, CLIENT_TUNIFORM) &&
         mem_at(s, OP_I64_STORE, at) && loop_tail(s, CE_J, 0, 1, 0, n);
}

/* H(tag, the N words at AT) to the 4 words at DST: the kernel hash, then
   limbs 2w and 2w + 1 of the digest joined into word w (as p2hash). */
static int client_hash(Sink *s, uint64_t tag, uint32_t at, uint64_t n, uint32_t dst) {
  unsigned w;
  int ok = i64_const(s, tag) && i64_const(s, at) && i64_const(s, n) && i64_const(s, CLIENT_P2D) &&
           i64_const(s, CLIENT_P2S) && op2(s, OP_CALL, CLIENT_P2 + KERNEL_HASH);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = i32_const(s, 0) && i32_const(s, 0) && mem_at(s, OP_I64_LOAD, CLIENT_P2D + 16u * w) && i32_const(s, 0) &&
         mem_at(s, OP_I64_LOAD, CLIENT_P2D + 16u * w + 8u) && i64_const(s, 32) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_OR) && mem_at(s, OP_I64_STORE, dst + 8u * w);
  return ok;
}

/* Pushes word W of the level-j sibling (32 bytes a level at PATH). */
static int client_sib(Sink *s, uint32_t path, unsigned w) {
  return op2(s, OP_LOCAL_GET, CE_J) && i32_const(s, 5) && put_byte(s, OP_I32_SHL) &&
         mem_at(s, OP_I64_LOAD, path + 8u * w);
}

/* Pushes word W of the current node at ROOT. */
static int client_cur(Sink *s, uint32_t root, unsigned w) {
  return i32_const(s, 0) && mem_at(s, OP_I64_LOAD, root + 8u * w);
}

/* The root of zk_member_fill and zk_path_fill to the 4 words at ROOT: the
   leaf H(2, K, 4) of the key at KEY, then for each level j the node H(3,
   l ++ r, 8), the current node left when bit j of the idx word at IDX is 0
   (the address local holds the bit). */
static int client_root(Sink *s, uint32_t key, uint32_t idx, uint32_t path, uint32_t root) {
  unsigned w;
  int ok = client_hash(s, 2, key, FR_WORDS, root) && client_loop(s) && i32_const(s, 0) &&
           mem_at(s, OP_I64_LOAD, idx) && op2(s, OP_LOCAL_GET, CE_J) && put_byte(s, OP_I64_EXTEND_I32_U) &&
           put_byte(s, OP_I64_SHR_U) && i64_const(s, 1) && put_byte(s, OP_I64_AND) && put_byte(s, OP_I32_WRAP_I64) &&
           op2(s, OP_LOCAL_SET, CE_AT);
  for (w = 0; w < FR_WORDS && ok; w++)
    ok = i32_const(s, 0) && client_sib(s, path, w) && client_cur(s, root, w) && op2(s, OP_LOCAL_GET, CE_AT) &&
         put_byte(s, OP_SELECT) && mem_at(s, OP_I64_STORE, CLIENT_P2W + 8u * w) && i32_const(s, 0) &&
         client_cur(s, root, w) && client_sib(s, path, w) && op2(s, OP_LOCAL_GET, CE_AT) && put_byte(s, OP_SELECT) &&
         mem_at(s, OP_I64_STORE, CLIENT_P2W + 8u * (FR_WORDS + w));
  return ok && client_hash(s, 3, CLIENT_P2W, 2u * FR_WORDS, root) && loop_tail(s, CE_J, 0, 1, 0, MERKLE_LEVELS);
}

/* vote [seed 4, pk_a 2048, pk_b 2048, m 16, w, K 4, e, u, idx, path 64]
   (D139) -> the block [4256, root 4, nf 4, e, u, w, mask 2048, body 16, K
   4, idx, path 64, m 16, r 32, e1 2048, e2 16] at CLIENT_VOUT. The tail
   from w on is saved first: pkenc (count CLIENT_IN) writes its block at
   byte 8 CLIENT_IN. Then the DRBG is replayed as pke_ballot: r (bit i at
   word i / 64, bit i mod 64), e1 and e2. nf = H(4, K ++ e ++ u, 6). */
static int part_client_vote(Sink *s, const void *arg) {
  (void)arg;
  return client_locals(s) && count_guard(s, CLIENT_VOTE_IN) &&
         client_copy(s, CLIENT_VTAIL, 8u * CLIENT_IN, CLIENT_VOTE_IN - CLIENT_IN) && i64_const(s, CLIENT_IN) &&
         op2(s, OP_CALL, CLIENT_ENTRY_PKENC) && op2(s, OP_LOCAL_SET, CE_H) && client_head(s, CLIENT_VOTE_OUT) &&
         client_copy(s, client_out(11), 8u * CLIENT_IN + 8u, CLIENT_OUT) &&
         client_root(s, CLIENT_VTAIL + 8u, CLIENT_VTAIL + 56u, CLIENT_VTAIL + 64u, client_out(0)) &&
         client_hash(s, 4, CLIENT_VTAIL + 8u, 6, client_out(4)) && client_copy(s, client_out(8), CLIENT_VTAIL + 40u, 2) &&
         client_copy(s, client_out(10), CLIENT_VTAIL, 1) && client_copy(s, client_out(2075), CLIENT_VTAIL + 8u, 4) &&
         client_copy(s, client_out(2079), CLIENT_VTAIL + 56u, 65) &&
         client_copy(s, client_out(2144), CLIENT_M, CLIENT_K) && client_drbg_reset(s) && client_loop(s) &&
         client_j8(s) && i64_const(s, 0) && mem_at(s, OP_I64_STORE, client_out(2160)) &&
         loop_tail(s, CE_J, 0, 1, 0, TFHE_POLY_N / 64u) && client_loop(s) && op2(s, OP_LOCAL_GET, CE_J) &&
         i32_const(s, 6) && put_byte(s, OP_I32_SHR_U) && i32_const(s, 3) && put_byte(s, OP_I32_SHL) &&
         op2(s, OP_LOCAL_TEE, CE_AT) && op2(s, OP_LOCAL_GET, CE_AT) && mem_at(s, OP_I64_LOAD, client_out(2160)) &&
         i32_const(s, 1) && op2(s, OP_CALL, CLIENT_DRBG_BYTES) && i64_const(s, 1) && put_byte(s, OP_I64_AND) &&
         op2(s, OP_LOCAL_GET, CE_J) && put_byte(s, OP_I64_EXTEND_I32_U) && put_byte(s, OP_I64_SHL) &&
         put_byte(s, OP_I64_OR) && mem_at(s, OP_I64_STORE, client_out(2160)) &&
         loop_tail(s, CE_J, 0, 1, 0, TFHE_POLY_N) && client_noise(s, client_out(2192), TFHE_POLY_N) &&
         client_noise(s, client_out(4240), CLIENT_K) && i64_const(s, CLIENT_VOUT) && put_byte(s, OP_END);
}

/* motion [K 4, e, ctx 4, idx, path 64] (D140) -> the block [82, root 4, mt
   4, e, ctx 4, K 4, idx, path 64] at CLIENT_VOUT; mt = H(6, K ++ e ++ ctx,
   9). */
static int part_client_motion(Sink *s, const void *arg) {
  (void)arg;
  return client_locals(s) && count_guard(s, CLIENT_MOTION_IN) && client_head(s, CLIENT_MOTION_OUT) &&
         client_root(s, 0, 72, 80, client_out(0)) && client_hash(s, 6, 0, 9, client_out(4)) &&
         client_copy(s, client_out(8), 32, 5) && client_copy(s, client_out(13), 0, 4) &&
         client_copy(s, client_out(17), 72, 65) && i64_const(s, CLIENT_VOUT) && put_byte(s, OP_END);
}

static int part_client_types(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 8) && typed_func(s, 3, TYPE_I32, 0) && typed_func(s, 1, TYPE_I32, 1) && func_type(s, 4, 0) &&
         typed_func(s, 1, TYPE_I64, 1) && func_type(s, 10, 0) && func_type(s, 3, 0) && func_type(s, 2, 0) &&
         func_type(s, 5, 0);
}

static int part_client_functions(Sink *s, const void *arg) {
  size_t i;
  int ok = put_uleb(s, CLIENT_FUNCS);
  (void)arg;
  for (i = 0; i < CLIENT_FUNCS && ok; i++) ok = put_uleb(s, client_types[i]);
  return ok;
}

static int part_client_memory(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 1) && put_byte(s, 1) && put_uleb(s, CLIENT_PAGES) && put_uleb(s, WASM_MAX_PAGES);
}

static int part_client_exports(Sink *s, const void *arg) {
  (void)arg;
  return put_uleb(s, 4) && put_name(s, "pkenc") && put_byte(s, 0) && put_uleb(s, CLIENT_ENTRY_PKENC) &&
         put_name(s, "vote") && put_byte(s, 0) && put_uleb(s, CLIENT_ENTRY_VOTE) && put_name(s, "motion") &&
         put_byte(s, 0) && put_uleb(s, CLIENT_ENTRY_MOTION) && put_name(s, "memory") && put_byte(s, 2) &&
         put_uleb(s, 0);
}

/* The kernel parts get a pointer to K = CLIENT_P2; the others get NULL. */
static int part_client_code(Sink *s, const void *arg) {
  static const Part parts[CLIENT_FUNCS] = {part_sha512,      part_client_drbg_bytes, part_client_tuniform,
                                           part_client_poly, part_client_pkenc,      part_reduce,
                                           part_mul,         part_add,               part_permute,
                                           part_hash,        part_client_vote,       part_client_motion};
  static const uint32_t kernel = CLIENT_P2;
  size_t i;
  int ok = put_uleb(s, CLIENT_FUNCS);
  (void)arg;
  for (i = 0; i < CLIENT_FUNCS && ok; i++)
    ok = sized(s, parts[i], i >= CLIENT_P2 && i < CLIENT_ENTRY_VOTE ? (const void *)&kernel : NULL);
  return ok;
}

int wasm_write_tfhe_client(FILE *out, FILE *err) {
  Sink s = {out, 0, err, 0, 0};
  size_t i;
  int ok = 1;
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_client_types, NULL) &&
       section(&s, SECTION_FUNCTION, part_client_functions, NULL) &&
       section(&s, SECTION_MEMORY, part_client_memory, NULL) &&
       section(&s, SECTION_EXPORT, part_client_exports, NULL) && section(&s, SECTION_CODE, part_client_code, NULL);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm tfhe client module\n", err);
  return ok;
}

int target_abi_line(const IrFunc *fn, FILE *out, FILE *err) {
  (void)err;
  fprintf(out, "%s\n", fn->name);
  return 1;
}

/* Both parts are the module bytes. */
int target_write(const IrProgram *prog, TargetPart part, FILE *out, FILE *err) {
  Sink s = {out, 0, err, 0, 0};
  size_t i;
  int stream = 0;
  int ok = 1;
  (void)part;
  for (i = 0; i < prog->func_count; i++) stream = stream || prog->funcs[i].stream;
  for (i = 0; stream && i < prog->func_count; i++) {
    if (strcmp(prog->funcs[i].name, "memory") == 0) {
      fputs("langc: REFUSE_EXPORT: memory: the name is reserved for the memory of a stream module\n", err);
      return 0;
    }
  }
  for (i = 0; i < sizeof header && ok; i++) ok = put_byte(&s, header[i]);
  ok = ok && section(&s, SECTION_TYPE, part_types, prog) && section(&s, SECTION_FUNCTION, part_functions, prog) &&
       section(&s, SECTION_MEMORY, part_memory, NULL) && section(&s, SECTION_GLOBAL, part_global, NULL) &&
       section(&s, SECTION_EXPORT, part_exports, prog) && section(&s, SECTION_CODE, part_code, prog);
  if (!ok && ferror(out)) fputs("langc: IO: -: cannot write the wasm module\n", err);
  return ok;
}
