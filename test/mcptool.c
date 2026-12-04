/* The `langc mcp` test tool (S9 U4, Q-S9-3, D463). It drives build/langc
   mcp over OS pipes (pipe, fork, execv; no temp file).
   Golden rows: the replies to test/mcp/requests.jsonl are the bytes of
   test/mcp/responses.jsonl (exit 0, one reply line each, `\n` framing).
   Computed rows: check, fmt and show-law on examples/graded/1..4, check on
   examples/graded/5-refused.lang, the list-base entries, and the show-law
   filters and statuses (an in-memory source has an open law). */
#define _DARWIN_C_SOURCE 1
#define _POSIX_C_SOURCE 200809L

#include <errno.h>
#include <fcntl.h>
#include <poll.h>
#include <signal.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <sys/types.h>
#include <sys/wait.h>
#include <unistd.h>

#include "../src/mcp.h"

#define TOOL_ARENA_BYTES ((size_t)64 * 1024 * 1024)
#define SLICE_HEAD "domain/domain.lang:"
/* A law after a declaration that does not check: its status is open. */
#define OPEN_SOURCE "bad : Bool\nbad = 3\nmyLaw : Eq Bool true true\nmyLaw = refl\n"

static char ARG_LANGC[] = "build/langc";
static char ARG_MCP[] = "mcp";
static char ARG_CHECK[] = "check";
static char ARG_JSON[] = "--json";

static const char *const GRADED[] = {
  "examples/graded/1-deposit-settle.lang",
  "examples/graded/2-vote-tally.lang",
  "examples/graded/3-withdraw.lang",
  "examples/graded/4-motion-enact.lang",
};
#define REFUSED "examples/graded/5-refused.lang"

/* A byte buffer on the heap, NUL-terminated after LEN when DATA is set. */
typedef struct {
  char *data;
  size_t len;
  size_t cap;
} Bytes;

static int bytes_put(Bytes *b, const char *s, size_t n) {
  if (b->len + n + 1 > b->cap) {
    size_t cap = (b->len + n + 1) * 2;
    char *data = realloc(b->data, cap);
    if (data == NULL) return 0;
    b->data = data;
    b->cap = cap;
  }
  if (n > 0) memcpy(b->data + b->len, s, n);
  b->len += n;
  b->data[b->len] = '\0';
  return 1;
}

static void bytes_free(Bytes *b) {
  free(b->data);
  b->data = NULL;
  b->len = 0;
  b->cap = 0;
}

static int read_file(const char *path, Bytes *b) {
  FILE *f = fopen(path, "rb");
  char chunk[4096];
  size_t n;
  int ok = f != NULL && bytes_put(b, "", 0);
  if (f == NULL) return 0;
  while ((n = fread(chunk, 1, sizeof chunk, f)) > 0) ok = bytes_put(b, chunk, n) && ok;
  ok = ok && !ferror(f);
  return fclose(f) == 0 && ok;
}

static size_t line_count(const char *s, size_t n) {
  size_t count = 0;
  size_t i;
  for (i = 0; i < n; i++) count += s[i] == '\n';
  return count;
}

/* The last line of the N bytes at S, without its newline: its length, and
   its first byte in START. */
static size_t last_line(const char *s, size_t n, size_t *start) {
  size_t end = n > 0 && s[n - 1] == '\n' ? n - 1 : n;
  size_t i = end;
  while (i > 0 && s[i - 1] != '\n') i--;
  *start = i;
  return end - i;
}

/* Runs ARGV with the IN_LEN bytes of IN on its stdin and its stdout in OUT.
   Returns 1 when the run ends, with the exit code in *STATUS (-1: no exit
   code). poll writes and reads at the same time, so a full pipe does not
   block the run. */
static int run_prog(char *const argv[], const char *in, size_t in_len, Bytes *out, int *status) {
  int to[2];
  int from[2];
  int st = 0;
  int ok = bytes_put(out, "", 0);
  int reading = 1;
  size_t sent = 0;
  pid_t pid;
  pid_t got;
  *status = -1;
  if (!ok || pipe(to) != 0) return 0;
  if (pipe(from) != 0) {
    close(to[0]);
    close(to[1]);
    return 0;
  }
  pid = fork();
  if (pid == 0) {
    dup2(to[0], 0);
    dup2(from[1], 1);
    close(to[0]);
    close(to[1]);
    close(from[0]);
    close(from[1]);
    execv(argv[0], argv);
    _exit(127);
  }
  close(to[0]);
  close(from[1]);
  if (pid < 0) {
    close(to[1]);
    close(from[0]);
    return 0;
  }
  int wfd = to[1];
  ok = fcntl(wfd, F_SETFL, O_NONBLOCK) == 0;
  if (in_len == 0) {
    close(wfd);
    wfd = -1;
  }
  while (ok && reading) {
    struct pollfd fds[2];
    fds[0].fd = from[0];
    fds[0].events = POLLIN;
    fds[0].revents = 0;
    fds[1].fd = wfd;
    fds[1].events = POLLOUT;
    fds[1].revents = 0;
    if (poll(fds, 2, -1) < 0) {
      ok = errno == EINTR;
      continue;
    }
    if (wfd >= 0 && (fds[1].revents & (POLLOUT | POLLERR | POLLHUP)) != 0) {
      ssize_t w = write(wfd, in + sent, in_len - sent);
      sent += w > 0 ? (size_t)w : 0;
      ok = w >= 0 || errno == EAGAIN || errno == EINTR;
      if (sent == in_len || !ok) {
        close(wfd);
        wfd = -1;
      }
    }
    if ((fds[0].revents & (POLLIN | POLLERR | POLLHUP)) != 0) {
      char chunk[4096];
      ssize_t r = read(from[0], chunk, sizeof chunk);
      if (r > 0) ok = bytes_put(out, chunk, (size_t)r);
      else if (r == 0) reading = 0;
      else ok = errno == EINTR || errno == EAGAIN;
    }
  }
  if (wfd >= 0) close(wfd);
  close(from[0]);
  do got = waitpid(pid, &st, 0);
  while (got < 0 && errno == EINTR);
  *status = got == pid && WIFEXITED(st) ? WEXITSTATUS(st) : -1;
  return ok && got == pid && sent == in_len;
}

/* The replies of `build/langc mcp` to the request lines REQ; 1 when it exits 0. */
static int run_mcp(const Bytes *req, Bytes *out) {
  char *argv[3];
  int status = -1;
  argv[0] = ARG_LANGC;
  argv[1] = ARG_MCP;
  argv[2] = NULL;
  return run_prog(argv, req->data, req->len, out, &status) && status == 0;
}

/* The stdout of `build/langc check --json PATH` (exit 0 or 1). */
static int run_check_json(const char *path, Bytes *out) {
  char *argv[5];
  char *arg = strdup(path);
  int status = -1;
  int ok;
  if (arg == NULL) return 0;
  argv[0] = ARG_LANGC;
  argv[1] = ARG_CHECK;
  argv[2] = ARG_JSON;
  argv[3] = arg;
  argv[4] = NULL;
  ok = run_prog(argv, "", 0, out, &status) && (status == 0 || status == 1);
  free(arg);
  return ok;
}

/* One `tools/call` request line in REQ: tool TOOL, the optional LEN bytes
   of SOURCE and the optional law name WORD. */
static int call_line(Bytes *req, const char *tool, const char *source, size_t len, const char *word) {
  char *text = NULL;
  size_t n = 0;
  FILE *f = open_memstream(&text, &n);
  int ok;
  if (f == NULL) return 0;
  fputs("{\"jsonrpc\":\"2.0\",\"id\":1,\"method\":\"tools/call\",\"params\":{\"name\":", f);
  mcp_put_json_str(tool, f);
  fputs(",\"arguments\":{", f);
  if (source != NULL) {
    fputs("\"source\":", f);
    mcp_put_json_bytes(source, len, f);
  }
  if (word != NULL) {
    fputs(source != NULL ? ",\"name\":" : "\"name\":", f);
    mcp_put_json_str(word, f);
  }
  fputs("}}}\n", f);
  ok = fclose(f) == 0 && text != NULL && bytes_put(req, text, n);
  free(text);
  return ok;
}

/* The tool text of one `tools/call` reply. */
typedef struct {
  const char *text;
  size_t len;
  int is_error;
} Reply;

/* Calls TOOL and reads its one reply line: exit 0, one `\n`-ended line,
   id 1, one text item and a boolean isError. */
static int tool_call(Arena *arena, const char *tool, const char *source, size_t len, const char *word, Reply *r) {
  Bytes req = {NULL, 0, 0};
  Bytes got = {NULL, 0, 0};
  JsonValue v;
  Diag diag;
  const JsonValue *result = NULL;
  const JsonValue *content = NULL;
  const JsonValue *flag = NULL;
  const JsonValue *text = NULL;
  diag_init(&diag);
  r->text = NULL;
  r->len = 0;
  r->is_error = 1;
  int ok = call_line(&req, tool, source, len, word) && run_mcp(&req, &got);
  ok = ok && got.len > 0 && got.data[got.len - 1] == '\n' && line_count(got.data, got.len) == 1;
  ok = ok && json_parse(arena, got.data, got.len - 1, &v, &diag);
  if (ok) result = json_member(&v, "result");
  if (result != NULL) content = json_member(result, "content");
  if (result != NULL) flag = json_member(result, "isError");
  if (content != NULL && content->kind == JSON_ARRAY && content->count == 1) text = json_member(content->first, "text");
  ok = ok && json_get_string(json_member(&v, "id")) == NULL && json_member(&v, "id") != NULL &&
       strcmp(json_member(&v, "id")->text, "1") == 0;
  ok = ok && flag != NULL && (flag->kind == JSON_TRUE || flag->kind == JSON_FALSE) && json_get_string(text) != NULL;
  if (ok) {
    r->text = text->text;
    r->len = text->len;
    r->is_error = flag->kind == JSON_TRUE;
  }
  if (!ok) fprintf(stderr, "mcptool: %s: the reply is not one tools/call result line\n", tool);
  bytes_free(&req);
  bytes_free(&got);
  return ok;
}

static int str_is(const JsonValue *v, const char *s) {
  const char *text = json_get_string(v);
  return text != NULL && strcmp(text, s) == 0;
}

static int str_nonempty(const JsonValue *v) {
  const char *text = json_get_string(v);
  return text != NULL && text[0] != '\0';
}

static int starts_with(const JsonValue *v, const char *head) {
  const char *text = json_get_string(v);
  return text != NULL && strncmp(text, head, strlen(head)) == 0;
}

/* The array member KEY of the JSON object on the last line of R. */
static const JsonValue *last_line_array(Arena *arena, const Reply *r, const char *key) {
  JsonValue *v = arena_alloc(arena, sizeof *v);
  Diag diag;
  size_t start = 0;
  size_t n = last_line(r->text, r->len, &start);
  const JsonValue *arr;
  diag_init(&diag);
  if (v == NULL || n == 0 || !json_parse(arena, r->text + start, n, v, &diag)) return NULL;
  arr = json_member(v, key);
  return arr != NULL && arr->kind == JSON_ARRAY ? arr : NULL;
}

/* The last line of R is the last line of `langc check --json PATH`. */
static int same_counts(const Reply *r, const char *path) {
  Bytes want = {NULL, 0, 0};
  size_t got_start = 0;
  size_t want_start = 0;
  int ok = run_check_json(path, &want);
  size_t got_len = last_line(r->text, r->len, &got_start);
  size_t want_len = ok ? last_line(want.data, want.len, &want_start) : 0;
  ok = ok && got_len > 0 && got_len == want_len && memcmp(r->text + got_start, want.data + want_start, got_len) == 0;
  bytes_free(&want);
  return ok;
}

/* Golden rows: the replies to test/mcp/requests.jsonl. */
static int golden_rows(size_t *count) {
  Bytes req = {NULL, 0, 0};
  Bytes want = {NULL, 0, 0};
  Bytes got = {NULL, 0, 0};
  int ok = read_file("test/mcp/requests.jsonl", &req) && read_file("test/mcp/responses.jsonl", &want) &&
           run_mcp(&req, &got);
  ok = ok && want.len > 0 && want.data[want.len - 1] == '\n' && got.len == want.len &&
       line_count(got.data, got.len) == line_count(want.data, want.len) && memcmp(got.data, want.data, want.len) == 0;
  *count += line_count(want.data, want.len);
  if (!ok) fprintf(stderr, "mcptool: the replies to test/mcp/requests.jsonl are not test/mcp/responses.jsonl\n");
  bytes_free(&req);
  bytes_free(&want);
  bytes_free(&got);
  return ok;
}

/* Each law of LAWS is discharged; with DOMAIN_ONLY each is from the domain. */
static int laws_discharged(const JsonValue *laws, int domain_only) {
  const JsonValue *law;
  int ok = laws != NULL && laws->count > 0;
  for (law = laws != NULL ? laws->first : NULL; law != NULL; law = law->next) {
    ok = ok && str_nonempty(json_member(law, "name")) && str_nonempty(json_member(law, "type")) &&
         str_is(json_member(law, "status"), "discharged") &&
         (str_is(json_member(law, "origin"), "domain") ||
          (!domain_only && str_is(json_member(law, "origin"), "source")));
  }
  return ok;
}

/* check, fmt and show-law on a graded example that checks. */
static int graded_row(Arena *arena, const char *path, size_t *count) {
  Bytes src = {NULL, 0, 0};
  Reply r;
  int ok = read_file(path, &src);
  int check = ok && tool_call(arena, "check", src.data, src.len, NULL, &r) && !r.is_error && same_counts(&r, path);
  int fmt = ok && tool_call(arena, "fmt", src.data, src.len, NULL, &r) && !r.is_error && r.len == src.len &&
            memcmp(r.text, src.data, src.len) == 0;
  int law = ok && tool_call(arena, "show-law", src.data, src.len, NULL, &r) && !r.is_error &&
            laws_discharged(last_line_array(arena, &r, "laws"), 0);
  if (!check) fprintf(stderr, "mcptool: %s: the check reply is not the langc check --json counts\n", path);
  if (!fmt) fprintf(stderr, "mcptool: %s: the fmt reply is not the file\n", path);
  if (!law) fprintf(stderr, "mcptool: %s: the show-law reply is not discharged laws\n", path);
  *count += 3;
  bytes_free(&src);
  return check && fmt && law;
}

/* check on 5-refused.lang: isError true, NAME_UNKNOWN, fix pack. */
static int refused_row(Arena *arena, size_t *count) {
  Bytes src = {NULL, 0, 0};
  Reply r;
  int ok = read_file(REFUSED, &src) && tool_call(arena, "check", src.data, src.len, NULL, &r) && r.is_error &&
           strstr(r.text, "\"code\":\"NAME_UNKNOWN\"") != NULL && strstr(r.text, "\"fix\":\"pack\"") != NULL &&
           same_counts(&r, REFUSED);
  if (!ok) fprintf(stderr, "mcptool: %s: the check reply is not NAME_UNKNOWN with fix pack\n", REFUSED);
  *count += 1;
  bytes_free(&src);
  return ok;
}

/* One list-base entry: name, kind, slice, type, and ctors for a data type only. */
static int base_entry(const JsonValue *e) {
  const JsonValue *ctors = json_member(e, "ctors");
  const JsonValue *kind = json_member(e, "kind");
  const JsonValue *c;
  int data = str_is(kind, "data");
  int ok = str_nonempty(json_member(e, "name")) && (data || str_is(kind, "def") || str_is(kind, "postulate")) &&
           starts_with(json_member(e, "slice"), SLICE_HEAD) && str_nonempty(json_member(e, "type")) &&
           (data ? ctors != NULL && ctors->kind == JSON_ARRAY : ctors == NULL);
  for (c = data && ctors != NULL ? ctors->first : NULL; c != NULL; c = c->next) {
    ok = ok && str_nonempty(json_member(c, "name")) && starts_with(json_member(c, "slice"), SLICE_HEAD);
  }
  return ok;
}

/* The ctor NAME of the data entry E. */
static int has_ctor(const JsonValue *e, const char *name) {
  const JsonValue *ctors = json_member(e, "ctors");
  const JsonValue *c;
  int found = 0;
  for (c = ctors != NULL ? ctors->first : NULL; c != NULL; c = c->next) found = found || str_is(json_member(c, "name"), name);
  return found;
}

/* list-base: one line, each entry well formed, FreeMon a data type with
   fmNil, fmAppend a def. domain/domain.lang has no postulate (D463). */
static int list_base_row(Arena *arena, size_t *count) {
  Reply r;
  const JsonValue *base = NULL;
  const JsonValue *e;
  int ok = tool_call(arena, "list-base", NULL, 0, NULL, &r) && !r.is_error && line_count(r.text, r.len) == 1;
  int free_mon = 0;
  int append = 0;
  if (ok) base = last_line_array(arena, &r, "base");
  ok = ok && base != NULL && base->count > 0;
  for (e = base != NULL ? base->first : NULL; e != NULL; e = e->next) {
    ok = ok && base_entry(e);
    free_mon = free_mon || (str_is(json_member(e, "name"), "FreeMon") && str_is(json_member(e, "kind"), "data") &&
                            has_ctor(e, "fmNil"));
    append = append || (str_is(json_member(e, "name"), "fmAppend") && str_is(json_member(e, "kind"), "def"));
  }
  ok = ok && free_mon && append;
  if (!ok) fprintf(stderr, "mcptool: the list-base reply is not the domain entries\n");
  *count += 1;
  return ok;
}

/* show-law: the domain laws, the fmUnitL filter, the nope miss, and an
   open law after a declaration that does not check. */
static int show_law_rows(Arena *arena, size_t *count) {
  Reply r;
  const JsonValue *laws = NULL;
  const JsonValue *law;
  int found = 0;
  int all = tool_call(arena, "show-law", NULL, 0, NULL, &r) && !r.is_error && line_count(r.text, r.len) == 1 &&
            laws_discharged(last_line_array(arena, &r, "laws"), 1);
  int one = tool_call(arena, "show-law", NULL, 0, "fmUnitL", &r) && !r.is_error &&
            (laws = last_line_array(arena, &r, "laws")) != NULL && laws->count == 1 &&
            str_is(json_member(laws->first, "name"), "fmUnitL") && laws_discharged(laws, 1);
  int miss = tool_call(arena, "show-law", NULL, 0, "nope", &r) && r.is_error &&
             strncmp(r.text, "{\"laws\":[]}\n", 12) == 0 && strstr(r.text, "\"code\":\"USAGE\"") != NULL;
  int open = tool_call(arena, "show-law", OPEN_SOURCE, strlen(OPEN_SOURCE), NULL, &r) && !r.is_error &&
             line_count(r.text, r.len) == 2 && (laws = last_line_array(arena, &r, "laws")) != NULL;
  for (law = open ? laws->first : NULL; law != NULL; law = law->next) {
    int mine = str_is(json_member(law, "name"), "myLaw");
    found += mine;
    open = open && (mine ? str_is(json_member(law, "origin"), "source") && str_is(json_member(law, "status"), "open")
                         : str_is(json_member(law, "origin"), "domain") &&
                               str_is(json_member(law, "status"), "discharged"));
  }
  open = open && found == 1;
  if (!all) fprintf(stderr, "mcptool: show-law: the domain laws are not all discharged\n");
  if (!one) fprintf(stderr, "mcptool: show-law fmUnitL: the reply is not the one law\n");
  if (!miss) fprintf(stderr, "mcptool: show-law nope: the reply is not the USAGE miss\n");
  if (!open) fprintf(stderr, "mcptool: show-law: the law after a failed declaration is not open\n");
  *count += 4;
  return all && one && miss && open;
}

int main(void) {
  Arena arena;
  size_t golden = 0;
  size_t computed = 0;
  size_t base = 0;
  size_t laws = 0;
  size_t i;
  int ok;
  signal(SIGPIPE, SIG_IGN);
  arena_init(&arena, TOOL_ARENA_BYTES);
  ok = golden_rows(&golden);
  for (i = 0; i < sizeof GRADED / sizeof GRADED[0]; i++) ok = graded_row(&arena, GRADED[i], &computed) && ok;
  ok = refused_row(&arena, &computed) && ok;
  ok = list_base_row(&arena, &base) && ok;
  ok = show_law_rows(&arena, &laws) && ok;
  arena_release(&arena);
  printf("mcp: %zu checked (%zu golden, %zu computed, %zu list-base, %zu show-law)\n", golden + computed + base + laws,
         golden, computed, base, laws);
  return ok ? 0 : 1;
}
