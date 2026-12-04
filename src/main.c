/* The langc command line. SHARED by the tcc kits.
   Exit 0: ok. Exit 1: the program is refused. Exit 2: usage or IO. */
#include <stdio.h>
#include <stdlib.h>
#include <string.h>

#include "front/check.h"
#include "front/fhe.h"
#include "front/fmt.h"
#include "front/front.h"
#include "front/lower.h"
#include "front/parser.h"
#include "mcp.h"
#include "target.h"

#define ARENA_LIMIT_BYTES ((size_t)1 << 30)

typedef enum {
  CMD_CHECK,
  CMD_EVAL,
  CMD_IR,
  CMD_ABI,
  CMD_BUILD,
  CMD_FMT,
  CMD_MCP
} Command;

typedef struct {
  Command command;
  const char *prog_path;
  const char *entry;
  char **args;
  int arg_count;
  const char *out_path;
  int runtime;
  int json;
  int words;
  const char *text; /* `mcp`: the program text in memory, or NULL (read prog_path) */
  size_t text_len;
  FILE *out; /* `mcp`: the capture of the tool text, or NULL (stdout) */
} Options;

static const struct {
  const char *word;
  Command command;
} COMMANDS[] = {
  {"check", CMD_CHECK},
  {"eval", CMD_EVAL},
  {"ir", CMD_IR},
  {"abi", CMD_ABI},
  {"build", CMD_BUILD},
  {"fmt", CMD_FMT},
  {"mcp", CMD_MCP},
};

static int usage(FILE *err) {
  fputs("usage: langc check [--json] PROG\n"
        "       langc eval PROG NAME [ARGS...]\n"
        "       langc eval --words PROG NAME [WORDS...]\n"
        "       langc ir [--words] PROG\n"
        "       langc abi [--words] PROG\n"
        "       langc build [--words] PROG -o OUT [--runtime]\n"
        "       langc fmt PROG\n"
        "       langc mcp\n"
        "       langc fhe N\n", err);
  return 2;
}

static int find_command(const char *word, Command *out) {
  for (size_t i = 0; i < sizeof COMMANDS / sizeof COMMANDS[0]; i++) {
    if (strcmp(COMMANDS[i].word, word) == 0) {
      *out = COMMANDS[i].command;
      return 1;
    }
  }
  return 0;
}

static int parse_build_options(int argc, char **argv, Options *opt, Diag *diag) {
  for (int i = 3 + opt->words; i < argc; i++) {
    int is_out = strcmp(argv[i], "-o") == 0 && i + 1 < argc;
    int is_runtime = strcmp(argv[i], "--runtime") == 0;
    if (!is_out && !is_runtime) return diag_fail(diag, "USAGE", NULL, "unknown build argument '%s'", argv[i]);
    opt->out_path = is_out ? argv[i + 1] : opt->out_path;
    opt->runtime |= is_runtime;
    i += is_out;
  }
  return opt->out_path != NULL ? 1 : diag_fail(diag, "USAGE", NULL, "build needs -o OUT");
}

static int parse_options(int argc, char **argv, Options *opt, Diag *diag) {
  memset(opt, 0, sizeof *opt);
  if (argc < 2 || !find_command(argv[1], &opt->command)) {
    return diag_fail(diag, "USAGE", NULL, "expected a command and a program path");
  }
  if (opt->command == CMD_MCP) return argc == 2 ? 1 : diag_fail(diag, "USAGE", NULL, "mcp takes no argument");
  if (argc < 3) return diag_fail(diag, "USAGE", NULL, "expected a command and a program path");
  opt->json = opt->command == CMD_CHECK && strcmp(argv[2], "--json") == 0;
  opt->words = opt->command != CMD_CHECK && opt->command != CMD_FMT && strcmp(argv[2], "--words") == 0;
  if (argc < 3 + opt->words) return diag_fail(diag, "USAGE", NULL, "expected a command and a program path");
  opt->prog_path = argv[2 + opt->json + opt->words];
  switch (opt->command) {
    case CMD_MCP: /* returned above */
    case CMD_CHECK:
    case CMD_IR:
    case CMD_ABI:
    case CMD_FMT:
      if (opt->json && argc == 3) return diag_fail(diag, "USAGE", NULL, "check --json needs a program path");
      return argc == 3 + opt->json + opt->words ? 1 : diag_fail(diag, "USAGE", NULL, "too many arguments");
    case CMD_EVAL:
      if (argc < 4 + opt->words) return diag_fail(diag, "USAGE", NULL, "eval needs a definition name");
      opt->entry = argv[3 + opt->words];
      opt->args = argv + 4 + opt->words;
      opt->arg_count = argc - 4 - opt->words;
      return 1;
    case CMD_BUILD:
      return parse_build_options(argc, argv, opt, diag);
  }
  return 0;
}

static int read_source(Arena *arena, const char *path, char **out, size_t *len, Diag *diag) {
  FILE *file = fopen(path, "rb");
  if (file == NULL) return diag_fail(diag, "IO", NULL, "cannot open %s", path);
  char *buf = arena_alloc(arena, SOURCE_MAX_BYTES + 1);
  size_t count = buf == NULL ? 0 : fread(buf, 1, SOURCE_MAX_BYTES + 1, file);
  int read_error = ferror(file);
  fclose(file);
  if (buf == NULL) return diag_fail(diag, "OOM", NULL, "no memory for %s", path);
  if (read_error) return diag_fail(diag, "IO", NULL, "cannot read %s", path);
  if (count > SOURCE_MAX_BYTES) return diag_fail(diag, "IO_SIZE", NULL, "%s is larger than %zu bytes", path, SOURCE_MAX_BYTES);
  *out = buf;
  *len = count;
  return 1;
}

/* The program text: the bytes of an `mcp` tool call (opt->text), else the
   file prog_path. */
static int load_source(const Options *opt, Arena *arena, const char **out, size_t *len, Diag *diag) {
  char *buf = NULL;
  if (opt->text == NULL) {
    int ok = read_source(arena, opt->prog_path, &buf, len, diag);
    *out = buf;
    return ok;
  }
  *out = opt->text;
  *len = opt->text_len;
  return opt->text_len <= SOURCE_MAX_BYTES
           ? 1
           : diag_fail(diag, "IO_SIZE", NULL, "%s is larger than %zu bytes", opt->prog_path, SOURCE_MAX_BYTES);
}

/* The output of a command: stdout, or the capture of an `mcp` tool. */
static FILE *out_of(const Options *opt) {
  return opt->out != NULL ? opt->out : stdout;
}

/* Lowers the entries, then runs the ir, abi or build command. */
static int run_target(const Options *opt, Machine *machine, Diag *diag) {
  IrProgram prog;
  FILE *out;
  size_t i;
  int ok = 1;
  if (!lower_program(machine, &prog, opt->words)) return 1;
  switch (opt->command) {
    case CMD_IR:
      ir_print(&prog, stdout);
      return 0;
    case CMD_ABI:
      for (i = 0; i < prog.func_count && ok; i++) ok = target_abi_line(&prog.funcs[i], stdout, stderr);
      return ok ? 0 : 1;
    case CMD_CHECK:
    case CMD_EVAL:
    case CMD_BUILD:
    case CMD_FMT:
    case CMD_MCP:
      break;
  }
  out = fopen(opt->out_path, "wb");
  if (out == NULL) return diag_fail(diag, "IO", NULL, "cannot write '%s'", opt->out_path) + 1;
  ok = target_write(&prog, opt->runtime ? TARGET_PART_RUNTIME : TARGET_PART_MAIN, out, stderr);
  return fclose(out) == 0 && ok ? 0 : 1;
}

static int run(const Options *opt, Arena *arena, Diag *diag) {
  char *text = NULL;
  size_t len = 0;
  if (!read_source(arena, opt->prog_path, &text, &len, diag)) return 2;
  Front front;
  if (!front_load(arena, opt->prog_path, text, len, &front, diag)) return 1;
  Machine machine;
  if (!check_program(arena, &front.decls, &machine, diag)) return 1;
  switch (opt->command) {
    case CMD_EVAL:
      return (opt->words ? eval_words_command : eval_command)(&machine, opt->entry, opt->args, opt->arg_count, stdout, stderr);
    case CMD_CHECK: /* run_check does check */
    case CMD_IR:
    case CMD_ABI:
    case CMD_BUILD:
    case CMD_FMT: /* run_fmt does fmt */
    case CMD_MCP: /* mcp_serve does mcp */
      break;
  }
  return run_target(opt, &machine, diag);
}

/* The span of declaration D. A domain declaration is in domain/domain.lang. */
static Span decl_span(const char *path, const Decl *d) {
  Span span = {d->origin == ORIGIN_DOMAIN ? "domain/domain.lang" : path, d->line, d->col, d->end_line, d->end_col};
  return span;
}

/* The offset after COUNT more newlines from AT, or LEN. */
static size_t skip_lines(const char *text, size_t len, size_t at, int count) {
  size_t pos = at;
  for (int n = 0; n < count && pos < len; pos++) n += text[pos] == '\n';
  return pos;
}

static int count_newlines(const char *text, size_t len) {
  int n = 0;
  for (size_t i = 0; i < len; i++) n += text[i] == '\n';
  return n;
}

/* Records W_NONCANON in WARN for the region of lines FIRST to LAST of
   declaration D (NULL for the tail). FOUND is the input text of the region,
   FIX its canonical text. */
static void warn_region(Arena *arena, const char *path, const Decl *d, int first, int last, const char *found,
                        size_t found_len, const char *fix, size_t fix_len, Diag *warn) {
  Span span = {path, first, 1, first, 1};
  for (size_t i = 0; i < found_len; i++) {
    unsigned char byte = (unsigned char)found[i];
    if (byte == '\n') {
      span.end_line++;
      span.end_col = 1;
    } else if ((byte & 0xC0u) != 0x80u) {
      span.end_col++;
    }
  }
  diag_fail_at(warn, "W_NONCANON", d != NULL ? d->name : NULL, span, NULL, NULL, NULL,
               "%s:%d:%d: lines %d to %d are not canonical; replace them with the fix text (the langc fmt output)",
               path, span.line, span.col, first, last);
  const char *found_copy = arena_strndup(arena, found, found_len);
  const char *fix_copy = fix_len == 0 ? "" : arena_strndup(arena, fix, fix_len);
  diag_attach(warn, fix_copy, found_copy, fix_copy);
}

/* Records one W_NONCANON in WARN for the first program region that differs
   from its canonical text (HANDOFF decision 3): region I runs from the line
   after declaration I-1 to the end of the last line of declaration I. The
   text after the last declaration is one more region (the tail). */
static void noncanon(Arena *arena, const char *path, const char *text, size_t len, const Front *front, Diag *warn) {
  const Decl *decls = front->decls.items + front->domain_count;
  size_t count = front->decls.count - front->domain_count;
  FmtText canon;
  size_t next_comment = 0;
  size_t pos = 0;
  int prev_line = 0;
  fmt_text_init(&canon, arena);
  for (size_t i = 0; i <= count && !warn->set && !canon.oom; i++) {
    int tail = i == count;
    size_t before = canon.len;
    size_t end = tail ? len : skip_lines(text, len, pos, decls[i].end_line - prev_line);
    if (tail) {
      fmt_tail(&canon, count, &front->toks, next_comment);
    } else {
      fmt_region(&canon, decls, i, &front->toks, &next_comment);
    }
    size_t fix_len = canon.len - before;
    int same = fix_len == end - pos && (fix_len == 0 || memcmp(canon.data + before, text + pos, fix_len) == 0);
    int lines = count_newlines(text + pos, end - pos);
    int last = tail ? prev_line + (lines > 0 ? lines : 1) : decls[i].end_line;
    if (!same && !canon.oom) {
      warn_region(arena, path, tail ? NULL : &decls[i], prev_line + 1, last, text + pos, end - pos, canon.data + before,
                  fix_len, warn);
    }
    prev_line = last;
    pos = end;
  }
}

/* The head of an application: the leftmost term of the spine. */
static const Term *app_head(const Term *term) {
  return term->kind == TERM_APP ? app_head(term->left) : term;
}

/* A law type: under zero or more Pis, an application with the head `Eq`. */
static int is_law_type(const Term *type) {
  return type != NULL && (type->kind == TERM_PI ? is_law_type(type->right)
                                                : type->kind == TERM_APP && app_head(type)->kind == TERM_VAR &&
                                                      strcmp(app_head(type)->name, "Eq") == 0);
}

/* The laws in decls[from, to): the defs with a law type. A postulate is not
   a law. */
static size_t count_laws(const Decl *decls, size_t from, size_t to) {
  return from >= to ? 0
                    : (size_t)(decls[from].kind == DECL_DEF && is_law_type(decls[from].type)) +
                          count_laws(decls, from + 1, to);
}

/* The last line of `check --json`. The count is the number of program
   declarations: after a parse failure, the complete ones and the failed
   one; after a lex failure, 0. The laws are the program laws (count_laws):
   all of them when the program is typed, else the laws before the failed
   declaration. */
static void print_progress(const Front *front, const Machine *machine, int parsed, int typed, FILE *out) {
  size_t done = front->lexed ? front->decls.count - front->domain_count : 0;
  size_t count = done + (size_t)(front->lexed && !parsed);
  size_t checked = machine->checked > front->domain_count ? machine->checked - front->domain_count : 0;
  size_t ok = typed ? count : parsed ? checked : 0;
  size_t last = machine->checked < front->decls.count ? machine->checked : front->decls.count;
  size_t laws = front->lexed ? count_laws(front->decls.items, front->domain_count, front->decls.count) : 0;
  size_t laws_ok = typed ? laws : parsed ? count_laws(front->decls.items, front->domain_count, last) : 0;
  fprintf(out, "{\"parsed\":\"%zu of %zu\",\"typed\":\"%zu of %zu\",\"laws\":\"%zu of %zu\"}\n",
          done, count, ok, count, laws_ok, laws);
}

/* `check` in both modes: the error (at most one), then the W_NONCANON
   warning (at most one), then `ok` (text) or the progress line (JSON). A
   warning does not change the exit code. */
static int run_check(const Options *opt, Arena *arena, Diag *diag) {
  const char *text = NULL;
  size_t len = 0;
  Front front;
  Machine machine;
  Diag warn;
  memset(&front, 0, sizeof front);
  memset(&machine, 0, sizeof machine);
  diag_init(&warn);
  int loaded = load_source(opt, arena, &text, &len, diag);
  int parsed = loaded && front_load(arena, opt->prog_path, text, len, &front, diag);
  int typed = parsed && check_program(arena, &front.decls, &machine, diag);
  if (parsed && !typed && machine.decl_failed) {
    diag_default_span(diag, decl_span(opt->prog_path, &front.decls.items[machine.checked]));
  }
  if (parsed) noncanon(arena, opt->prog_path, text, len, &front, &warn);
  if (opt->json) {
    if (diag->set) diag_print_json(diag, out_of(opt));
    if (warn.set) diag_print_json(&warn, out_of(opt));
    print_progress(&front, &machine, parsed, typed, out_of(opt));
  } else {
    if (diag->set) diag_print(diag, stderr);
    if (warn.set) diag_print(&warn, stderr);
    if (typed) puts("ok");
  }
  return typed ? 0 : loaded ? 1 : 2;
}

/* Lexes and parses the program only (no domain, no check), then prints the
   canonical text. */
static int run_fmt(const Options *opt, Arena *arena, Diag *diag) {
  const char *text = NULL;
  size_t len = 0;
  if (!load_source(opt, arena, &text, &len, diag)) return 2;
  TokenList toks;
  DeclList decls = {NULL, 0, 0};
  if (!lex_source(arena, opt->prog_path, text, len, &toks, diag)) return 1;
  if (!parse_source(arena, opt->prog_path, ORIGIN_PROGRAM, &toks, &decls, diag)) return 1;
  FmtText out;
  fmt_text_init(&out, arena);
  if (!fmt_program(&out, decls.items, decls.count, &toks)) {
    return diag_fail(diag, "OOM", NULL, "no memory for the canonical text of %s", opt->prog_path) + 2;
  }
  size_t written = out.len == 0 ? 0 : fwrite(out.data, 1, out.len, out_of(opt));
  if (written != out.len || fflush(out_of(opt)) != 0) return diag_fail(diag, "IO", NULL, "cannot write the canonical text") + 2;
  return 0;
}

/* `langc fhe N` (S5 U4a): prints the FHE circuits of front/fhe.h at N
   ballots. It has its own branch in main(), because parse_options reads
   argv[2] as PROG. */
static int run_fhe(int argc, char **argv) {
  static FheCircuit c;
  char *end = NULL;
  unsigned long n = argc == 3 ? strtoul(argv[2], &end, 10) : 0;
  if (argc != 3 || end == argv[2] || *end != '\0' || n < 1 || n > FHE_N_MAX) return usage(stderr);
  for (unsigned kind = 0; kind < FHE_PRINTED; kind++) {
    if (!fhe_build(&c, (FheKind)kind, (unsigned)n)) {
      fprintf(stderr, "langc: FHE_BUILD: %s\n", c.name);
      return 1;
    }
    fhe_print(&c, stdout);
  }
  return fflush(stdout) == 0 ? 0 : 2;
}

/* The kind word of a declaration (`list-base`, `show-law`). */
static const char *decl_kind_word(DeclKind kind) {
  switch (kind) {
    case DECL_DEF:
      return "def";
    case DECL_AXIOM:
      return "postulate";
    case DECL_FAMILY:
      return "data";
  }
  return "def";
}

/* The canonical type of D on one line as a JSON string: the type term, or
   for a data type the head line `data N params : Type where`. */
static void put_decl_type(Arena *arena, const Decl *d, FILE *out) {
  FmtText text;
  fmt_text_init(&text, arena);
  if (d->type != NULL) fmt_term_text(&text, d->type);
  else fmt_decl(&text, d);
  const char *nl = text.oom || text.len == 0 ? NULL : memchr(text.data, '\n', text.len);
  size_t len = text.oom ? 0 : nl != NULL ? (size_t)(nl - text.data) : text.len;
  mcp_put_json_bytes(text.data, len, out);
}

/* The `list-base` tool of `langc mcp` (Q-S9-4 (a), D461): one JSON line,
   each declaration of the compiled-in domain/domain.lang with its kind,
   its slice (its span in domain/domain.lang) and its canonical type, and
   for a data type each constructor with the slice of its line. */
static int list_base(Arena *arena, FILE *out, Diag *diag) {
  Front front;
  memset(&front, 0, sizeof front);
  if (!front_load(arena, "<domain>", "", 0, &front, diag)) return 1;
  fputs("{\"base\":[", out);
  for (size_t i = 0; i < front.domain_count; i++) {
    const Decl *d = &front.decls.items[i];
    fputs(i == 0 ? "{\"name\":" : ",{\"name\":", out);
    mcp_put_json_str(d->name, out);
    fputs(",\"kind\":", out);
    mcp_put_json_str(decl_kind_word(d->kind), out);
    fprintf(out, ",\"slice\":\"domain/domain.lang:%d:%d-%d:%d\",\"type\":", d->line, d->col, d->end_line, d->end_col);
    put_decl_type(arena, d, out);
    if (d->kind == DECL_FAMILY) {
      fputs(",\"ctors\":[", out);
      for (size_t c = 0; c < d->ctor_count; c++) {
        fputs(c == 0 ? "{\"name\":" : ",{\"name\":", out);
        mcp_put_json_str(d->ctors[c].name, out);
        fprintf(out, ",\"slice\":\"domain/domain.lang:%d:%d\"}", d->ctors[c].line, d->ctors[c].col);
      }
      fputc(']', out);
    }
    fputc('}', out);
  }
  fputs("]}\n", out);
  return 0;
}

/* The `show-law` tool of `langc mcp` (Q-S9-4 (a), D461): the laws
   (count_laws: the defs with a law type) of the domain and of the optional
   program TEXT, each with its name, its origin, its canonical type and its
   status (discharged: the check accepts it; open: the check stops before
   it), as one JSON line after the check diagnostic, if any. NAME selects
   the laws of that name. A program that does not parse, or a NAME with no
   law, gives the diagnostic line and isError true. */
static int show_law(Arena *arena, const char *text, size_t len, const char *name, FILE *out, Diag *diag) {
  Front front;
  Machine machine;
  Diag miss;
  size_t shown = 0;
  memset(&front, 0, sizeof front);
  memset(&machine, 0, sizeof machine);
  diag_init(&miss);
  int sized = text == NULL || len <= SOURCE_MAX_BYTES ||
              diag_fail(diag, "IO_SIZE", NULL, "source is larger than %zu bytes", SOURCE_MAX_BYTES);
  if (!sized || !front_load(arena, "source", text != NULL ? text : "", text != NULL ? len : 0, &front, diag)) {
    diag_print_json(diag, out);
    return 1;
  }
  int typed = check_program(arena, &front.decls, &machine, diag);
  if (!typed && machine.decl_failed) diag_default_span(diag, decl_span("source", &front.decls.items[machine.checked]));
  if (diag->set) diag_print_json(diag, out);
  fputs("{\"laws\":[", out);
  for (size_t i = 0; i < front.decls.count; i++) {
    const Decl *d = &front.decls.items[i];
    if (count_laws(front.decls.items, i, i + 1) == 1 && (name == NULL || strcmp(name, d->name) == 0)) {
      fputs(shown == 0 ? "{\"name\":" : ",{\"name\":", out);
      mcp_put_json_str(d->name, out);
      fputs(d->origin == ORIGIN_DOMAIN ? ",\"origin\":\"domain\",\"type\":" : ",\"origin\":\"source\",\"type\":", out);
      put_decl_type(arena, d, out);
      fputs(typed || i < machine.checked ? ",\"status\":\"discharged\"}" : ",\"status\":\"open\"}", out);
      shown++;
    }
  }
  fputs("]}\n", out);
  if (name == NULL || shown > 0) return 0;
  diag_fail(&miss, "USAGE", NULL, "no law %s in the domain or the source", name);
  diag_print_json(&miss, out);
  return 1;
}

/* The tools of `langc mcp` (Q-S9-4 (a)): TOOL on the LEN bytes of the
   program TEXT, the tool text on OUT. Returns 0, or 1 for isError true. */
static int mcp_tool(McpTool tool, const char *text, size_t len, const char *name, FILE *out) {
  Options opt;
  Diag diag;
  Arena arena;
  int status = 0;
  memset(&opt, 0, sizeof opt);
  opt.json = 1;
  opt.prog_path = "source";
  opt.text = text;
  opt.text_len = len;
  opt.out = out;
  diag_init(&diag);
  arena_init(&arena, ARENA_LIMIT_BYTES);
  switch (tool) {
    case MCP_TOOL_CHECK:
      opt.command = CMD_CHECK;
      status = run_check(&opt, &arena, &diag);
      break;
    case MCP_TOOL_FMT:
      opt.command = CMD_FMT;
      status = run_fmt(&opt, &arena, &diag);
      if (status != 0 && diag.set) diag_print_json(&diag, out);
      break;
    case MCP_TOOL_LIST_BASE:
      status = list_base(&arena, out, &diag);
      if (status != 0 && diag.set) diag_print_json(&diag, out);
      break;
    case MCP_TOOL_SHOW_LAW:
      status = show_law(&arena, text, len, name, out, &diag);
      break;
  }
  arena_release(&arena);
  return status != 0;
}

int main(int argc, char **argv) {
  if (argc >= 2 && strcmp(argv[1], "fhe") == 0) return run_fhe(argc, argv);
  Diag diag;
  diag_init(&diag);
  Options opt;
  if (!parse_options(argc, argv, &opt, &diag)) {
    diag_print(&diag, stderr);
    return usage(stderr);
  }
  if (opt.command == CMD_MCP) return mcp_serve(mcp_tool, stdin, stdout);
  Arena arena;
  arena_init(&arena, ARENA_LIMIT_BYTES);
  int status = opt.command == CMD_FMT     ? run_fmt(&opt, &arena, &diag)
               : opt.command == CMD_CHECK ? run_check(&opt, &arena, &diag)
                                          : run(&opt, &arena, &diag);
  arena_release(&arena);
  /* run_check prints its own diagnostics. */
  if (status != 0 && diag.set && opt.command != CMD_CHECK) diag_print(&diag, stderr);
  return status;
}
