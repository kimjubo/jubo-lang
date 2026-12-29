/* Jubo runtime: memory failures, printing, files, threads. Compiled once and cached. */
#define _GNU_SOURCE
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <math.h>
#ifdef _WIN32
#define WIN32_LEAN_AND_MEAN
#include <windows.h>
#include <shellapi.h>
#include <objbase.h>
#include <io.h>
#include <fcntl.h>
#include <time.h>
#else
#include <pthread.h>
#include <signal.h>
#include <unistd.h>
#include <time.h>
#include <errno.h>
#include <fcntl.h>
#include <dirent.h>
#include <sys/resource.h>
#include <sys/stat.h>
#include <sys/wait.h>
#endif

typedef struct { uint8_t *data; int64_t len; int64_t cap; } Vec;
extern void jubo_main(void);
extern const char *const jubo_files[]; /* a line is file number << 20 | line */
static int g_argc;
static char **g_argv;
static char outb[1 << 16];
static size_t outn;

static void flush_out(void) {
    if (outn) fwrite(outb, 1, outn, stdout);
    outn = 0;
    fflush(stdout);
}
#ifdef _WIN32
static CRITICAL_SECTION trap_mu;
static void trap_lock(void) { EnterCriticalSection(&trap_mu); }
#else
static pthread_mutex_t trap_mu = PTHREAD_MUTEX_INITIALIZER;
static void trap_lock(void) { pthread_mutex_lock(&trap_mu); }
#endif
/* Only the first failure is reported; the process ends while the lock is held. */
_Noreturn static void die(const char *msg, size_t n, int32_t line) {
    trap_lock();
    flush_out();
    fwrite("멈춤: ", 1, sizeof("멈춤: ") - 1, stderr);
    fwrite(msg, 1, n, stderr);
    int f = line >> 20, n1 = line & 0xFFFFF;
    if (f) fprintf(stderr, " (%s %d번째 줄)", jubo_files[f], n1);
    else if (line) fprintf(stderr, " (%d번째 줄)", n1);
    fputc('\n', stderr);
    fflush(stderr);
    _Exit(101);
}
#define DIE(line, ...) do { char b_[256]; int n_ = snprintf(b_, sizeof b_, __VA_ARGS__); die(b_, (size_t)n_, line); } while (0)

_Noreturn void jubo_trap_overflow(int32_t line) { DIE(line, "숫자가 타입 범위를 넘침"); }
_Noreturn void jubo_trap_div0(int32_t line) { DIE(line, "0으로 나눔"); }
_Noreturn void jubo_trap_index(int64_t i, int64_t len, int32_t sg, int32_t line) {
    if (sg) DIE(line, "번호 %lld: 범위 밖 (길이 %lld)", (long long)i, (long long)len);
    DIE(line, "번호 %llu: 범위 밖 (길이 %lld)", (unsigned long long)i, (long long)len);
}
_Noreturn void jubo_trap_shift(int64_t i, int32_t sg, int32_t bits, int32_t line) {
    if (sg) DIE(line, "%lld칸은 밀 수 없음. %d칸 미만이어야 함", (long long)i, bits);
    DIE(line, "%llu칸은 밀 수 없음. %d칸 미만이어야 함", (unsigned long long)i, bits);
}
_Noreturn void jubo_trap_cast(int64_t i, int32_t sg, const char *ty, int32_t line) {
    if (sg) DIE(line, "%lld: %s에 안 들어감", (long long)i, ty);
    DIE(line, "%llu: %s에 안 들어감", (unsigned long long)i, ty);
}
_Noreturn void jubo_trap_len(int64_t n, int32_t line) { DIE(line, "배열 길이가 %lld", (long long)n); }
_Noreturn void jubo_trap_pop(int32_t line) { DIE(line, "빈 배열에서 pop"); }
_Noreturn void jubo_trap_substr(int64_t a, int64_t b, int64_t n, int32_t line) { DIE(line, "자르는 범위 %lld..%lld가 잘못됨. 길이는 %lld", (long long)a, (long long)b, (long long)n); }
_Noreturn void jubo_trap_msg(const char *p, int64_t n, int32_t line) { die(p, (size_t)n, line); }
_Noreturn void jubo_trap_key(int32_t line) { DIE(line, "맵에 없는 열쇠"); }
_Noreturn void jubo_trap_oom(void) { DIE(0, "메모리 부족"); }

static void *xmalloc(size_t n) { void *p = malloc(n ? n : 1); if (!p) jubo_trap_oom(); return p; }

/* Blocks of up to 1024 bytes come from per-thread free lists, one per 16-byte step.
   The compiler inlines the fast path; see ALLOC in llvm.rs. */
#ifdef JUBO_PLAIN_ALLOC
static void *get(size_t n) { return xmalloc(n); }
static void put(void *p, size_t n) { (void)n; free(p); }
#else
_Thread_local void *jubo_free_lists[65];
static _Thread_local char *bump, *bump_end;
static _Thread_local size_t chunk;
void *jubo_refill(int64_t cls) {
    size_t sz = (size_t)(cls ? cls : 1) * 16;
    size_t n = 4096 / sz;
    if ((size_t)(bump_end - bump) < n * sz) {
        chunk = chunk ? (chunk < ((size_t)1 << 22) ? chunk * 2 : chunk) : 65536;
        bump = xmalloc(chunk + 16);
        bump_end = bump + chunk;
        bump = (char *)(((uintptr_t)bump + 15) & ~(uintptr_t)15);
    }
    char *p = bump;
    bump += n * sz;
    for (size_t i = 1; i < n; i++) *(void **)(p + i * sz) = i + 1 < n ? p + (i + 1) * sz : 0;
    jubo_free_lists[cls] = n > 1 ? p + sz : 0;
    return p;
}
static void *get(size_t n) {
    if (n > 1024) return xmalloc(n);
    size_t c = (n + 15) / 16;
    void **p = jubo_free_lists[c];
    if (!p) return jubo_refill((int64_t)c);
    jubo_free_lists[c] = *p;
    return p;
}
static void put(void *p, size_t n) {
    if (n > 1024) { free(p); return; }
    size_t c = (n + 15) / 16;
    *(void **)p = jubo_free_lists[c];
    jubo_free_lists[c] = p;
}
#endif
void *jubo_zeroed(int64_t n) {
    if (n > 1024) { void *p = calloc((size_t)n, 1); if (!p) jubo_trap_oom(); return p; }
    void *p = get((size_t)n);
    memset(p, 0, (size_t)n);
    return p;
}

/* Grow so that `need` elements fit. */
void jubo_grow(Vec *v, int64_t need, int64_t size) {
    int64_t cap = v->cap < 4 ? 8 : v->cap * 2;
    if (size == 1 && cap < 32) cap = 32;
    if (cap < need) cap = need;
    if (cap > INT64_MAX / 2 / size) jubo_trap_oom();
    size_t old = (size_t)(v->cap * size), now = (size_t)(cap * size);
    void *p;
    if (old > 1024) { p = realloc(v->data, now); if (!p) jubo_trap_oom(); }
    else {
        p = get(now);
        if (v->len) memcpy(p, v->data, (size_t)(v->len * size));
        if (old) put(v->data, old);
    }
    v->data = p;
    v->cap = cap;
}

int64_t jubo_fmt_i64(char *b, int64_t v) {
    char t[24];
    int n = 0, k = 0;
    uint64_t u = v < 0 ? 0 - (uint64_t)v : (uint64_t)v;
    do { t[n++] = (char)('0' + u % 10); u /= 10; } while (u);
    if (v < 0) b[k++] = '-';
    while (n) b[k++] = t[--n];
    return k;
}
int64_t jubo_fmt_u64(char *b, uint64_t u) {
    char t[24];
    int n = 0, k = 0;
    do { t[n++] = (char)('0' + u % 10); u /= 10; } while (u);
    while (n) b[k++] = t[--n];
    return k;
}
int64_t jubo_fmt_bool(char *b, int32_t v) { memcpy(b, v ? "true" : "false", v ? 4 : 5); return v ? 4 : 5; }
/* Shortest decimal that reads back as the same number. b holds at least 40 bytes. */
int64_t jubo_fmt_f64(char *b, double x) {
    if (x != x) { memcpy(b, "nan", 3); return 3; }
    if (isinf(x)) { memcpy(b, x > 0 ? "inf" : "-inf", 4); return x > 0 ? 3 : 4; }
    if (x == 0) { memcpy(b, signbit(x) ? "-0.0" : "0.0", 4); return signbit(x) ? 4 : 3; }
    char *o = b;
    if (fabs(x) < 1e15 && x == (double)(int64_t)x) { o += jubo_fmt_i64(o, (int64_t)x); *o++ = '.'; *o++ = '0'; return o - b; }
    char t[48];
    for (int p = 0; p < 17; p++) { snprintf(t, sizeof t, "%.*e", p, x); if (strtod(t, 0) == x) break; }
    char d[24];
    int n = 0, e = 0;
    char *s = t;
    if (*s == '-') { *o++ = '-'; s++; }
    for (; *s && *s != 'e'; s++) if (*s >= '0' && *s <= '9') d[n++] = *s;
    if (*s == 'e') e = atoi(s + 1);
    while (n > 1 && d[n - 1] == '0') n--;
    if (e >= 0 && e < 16) {
        for (int i = 0; i <= e; i++) *o++ = i < n ? d[i] : '0';
        *o++ = '.';
        if (n <= e + 1) *o++ = '0';
        for (int i = e + 1; i < n; i++) *o++ = d[i];
    } else if (e < 0 && e >= -5) {
        *o++ = '0'; *o++ = '.';
        for (int i = 0; i < -e - 1; i++) *o++ = '0';
        for (int i = 0; i < n; i++) *o++ = d[i];
    } else {
        *o++ = d[0]; *o++ = '.';
        if (n == 1) *o++ = '0';
        for (int i = 1; i < n; i++) *o++ = d[i];
        *o++ = 'e';
        o += jubo_fmt_i64(o, e);
    }
    return o - b;
}
void jubo_out(const char *p, int64_t n) {
    if (outn + (size_t)n > sizeof outb) { flush_out(); if ((size_t)n > sizeof outb) { fwrite(p, 1, (size_t)n, stdout); return; } }
    memcpy(outb + outn, p, (size_t)n);
    outn += (size_t)n;
}
int32_t jubo_strcmp(const uint8_t *a, int64_t an, const uint8_t *b, int64_t bn) {
    int64_t n = an < bn ? an : bn;
    int c = n ? memcmp(a, b, (size_t)n) : 0;
    return c ? c : (an > bn) - (an < bn);
}

#define CHUNK ((int64_t)1 << 30)
#define SUMFN(name, T, LO, HI) \
__int128 name(const T *a, int64_t n) { \
    __int128 s = 0; \
    while (n > 0) { \
        int64_t m = n < CHUNK ? n : CHUNK; \
        int64_t lo = 0, hi = 0; \
        for (int64_t i = 0; i < m; i++) { lo += (int64_t)(LO); hi += (int64_t)(HI); } \
        s += (__int128)hi * ((__int128)1 << 32) + lo; \
        a += m; n -= m; \
    } \
    return s; \
}
static SUMFN(sum_i64, int64_t, (uint32_t)a[i], a[i] >> 32)
static SUMFN(sum_u64, uint64_t, (uint32_t)a[i], a[i] >> 32)
static SUMFN(sum_i32, int32_t, a[i], 0)
static SUMFN(sum_u32, uint32_t, a[i], 0)
static SUMFN(sum_u8, uint8_t, a[i], 0)
static int64_t fit(__int128 s, int32_t line) { if (s > INT64_MAX || s < INT64_MIN) jubo_trap_overflow(line); return (int64_t)s; }
int64_t jubo_sum_i64(const int64_t *a, int64_t n, int32_t line) { return fit(sum_i64(a, n), line); }
int64_t jubo_sum_i32(const int32_t *a, int64_t n, int32_t line) { return fit(sum_i32(a, n), line); }
int64_t jubo_sum_u32(const uint32_t *a, int64_t n, int32_t line) { return fit(sum_u32(a, n), line); }
int64_t jubo_sum_u8(const uint8_t *a, int64_t n, int32_t line) { return fit(sum_u8(a, n), line); }
uint64_t jubo_sum_u64(const uint64_t *a, int64_t n, int32_t line) { __int128 s = sum_u64(a, n); if (s > UINT64_MAX) jubo_trap_overflow(line); return (uint64_t)s; }
/* Eight running totals: the same answer on every machine, and room for SIMD. */
double jubo_sum_f64(const double *a, int64_t n, int32_t line) {
    (void)line;
    double l[8] = {0};
    int64_t i = 0;
    for (; i + 8 <= n; i += 8) for (int k = 0; k < 8; k++) l[k] += a[i + k];
    for (; i < n; i++) l[i & 7] += a[i];
    return ((l[0] + l[4]) + (l[2] + l[6])) + ((l[1] + l[5]) + (l[3] + l[7]));
}

static char *cstr(const uint8_t *p, int64_t n) { char *s = xmalloc((size_t)n + 1); if (n) memcpy(s, p, (size_t)n); s[n] = 0; return s; }
static void slurp(Vec *out, FILE *f) {
    out->data = 0; out->len = 0; out->cap = 0;
    for (;;) {
        if (out->cap - out->len < 65536) jubo_grow(out, out->len + 65536, 1);
        size_t r = fread(out->data + out->len, 1, (size_t)(out->cap - out->len), f);
        if (!r) break;
        out->len += (int64_t)r;
    }
}
_Noreturn static void die_file(const char *what, const char *name, int32_t line) {
    size_t n = strlen(what) + strlen(name);
    char *m = xmalloc(n + 1);
    strcpy(m, what); strcat(m, name);
    die(m, n, line);
}
#ifdef _WIN32
static FILE *open_utf8(const char *n, const wchar_t *mode) {
    wchar_t w[4096];
    if (!MultiByteToWideChar(CP_UTF8, 0, n, -1, w, 4096)) return 0;
    return _wfopen(w, mode);
}
#define OPEN_R(n) open_utf8(n, L"rb")
#define OPEN_W(n) open_utf8(n, L"wb")
#else
#define OPEN_R(n) fopen(n, "rb")
#define OPEN_W(n) fopen(n, "wb")
#endif
void jubo_read_file(Vec *out, const uint8_t *p, int64_t n, int32_t line) {
    char *name = cstr(p, n);
    FILE *f = OPEN_R(name);
    if (!f) die_file("파일을 읽을 수 없음: ", name, line);
    slurp(out, f);
    if (ferror(f)) die_file("파일을 읽을 수 없음: ", name, line);
    fclose(f);
    free(name);
}
void jubo_write_file(const uint8_t *p, int64_t n, const uint8_t *d, int64_t dn, int32_t line) {
    char *name = cstr(p, n);
    FILE *f = OPEN_W(name);
    if (!f) die_file("파일을 쓸 수 없음: ", name, line);
    size_t w = dn ? fwrite(d, 1, (size_t)dn, f) : 0;
    if (fclose(f) || w != (size_t)dn) die_file("파일을 쓸 수 없음: ", name, line);
    free(name);
}
void jubo_input(Vec *out) { slurp(out, stdin); }
void jubo_args(Vec *out) {
    int n = g_argc > 1 ? g_argc - 1 : 0;
    Vec *v = get((size_t)(n + 1) * sizeof(Vec));
    for (int i = 0; i < n; i++) {
        int64_t l = (int64_t)strlen(g_argv[i + 1]);
        v[i].data = get((size_t)l + 1);
        memcpy(v[i].data, g_argv[i + 1], (size_t)l);
        v[i].len = l; v[i].cap = l + 1;
    }
    out->data = (uint8_t *)v; out->len = n; out->cap = n + 1;
}
static char *trimmed(const uint8_t **p, int64_t *n) {
#define SP(c) ((c) == ' ' || (c) == '\t' || (c) == '\r' || (c) == '\n')
    const uint8_t *s = *p; int64_t k = *n;
    while (k && SP(s[0])) { s++; k--; }
    while (k && SP(s[k - 1])) k--;
    *p = s; *n = k;
    return cstr(s, k);
}
_Noreturn static void bad_num(const uint8_t *p, int64_t n, int32_t line) { char *s = cstr(p, n); die_file("숫자가 아님: ", s, line); }
int64_t jubo_parse_int(const uint8_t *p, int64_t n, int32_t line) {
    const uint8_t *s = p; int64_t k = n;
    free(trimmed(&s, &k));
    int neg = k && s[0] == '-';
    int64_t i = neg, v = 0;
    if (i == k) bad_num(p, n, line);
    for (; i < k; i++) {
        if (s[i] < '0' || s[i] > '9') bad_num(p, n, line);
        if (__builtin_mul_overflow(v, (int64_t)10, &v) || __builtin_sub_overflow(v, (int64_t)(s[i] - '0'), &v)) bad_num(p, n, line);
    }
    if (!neg) { if (v == INT64_MIN) bad_num(p, n, line); v = -v; }
    return v;
}
double jubo_parse_float(const uint8_t *p, int64_t n, int32_t line) {
    const uint8_t *s = p; int64_t k = n;
    char *t = trimmed(&s, &k);
    int dig = 0;
    for (int64_t i = 0; i < k; i++) {
        char c = t[i];
        if (c >= '0' && c <= '9') dig = 1;
        else if (c == '.') {}
        else if ((c == '-' || c == '+') && (i == 0 || t[i - 1] == 'e' || t[i - 1] == 'E')) {}
        else if ((c == 'e' || c == 'E') && dig) {}
        else bad_num(p, n, line);
    }
    char *end;
    double v = strtod(t, &end);
    if (!dig || *end || end == t) bad_num(p, n, line);
    free(t);
    return v;
}

/* ---- the outside world: failure is 0, never a stop. host.rs gives the same answers ---- */
static void set_text(Vec *v, const char *p, size_t n) {
    v->data = get(n + 1);
    if (n) memcpy(v->data, p, n);
    v->len = (int64_t)n; v->cap = (int64_t)n + 1;
}
static void drop_text(Vec *v) { if (v->cap) put(v->data, (size_t)v->cap); v->data = 0; v->len = v->cap = 0; }
static void add_name(Vec *v, const char *p) {
    if (v->len == v->cap) jubo_grow(v, v->len + 1, sizeof(Vec));
    set_text((Vec *)v->data + v->len++, p, strlen(p));
}
static int by_bytes(const void *a, const void *b) { const Vec *x = a, *y = b; return jubo_strcmp(x->data, x->len, y->data, y->len); }
static int32_t give_names(Vec *out, Vec *v, int ok) {
    if (!ok) {
        for (int64_t i = 0; i < v->len; i++) drop_text((Vec *)v->data + i);
        if (v->cap) put(v->data, (size_t)v->cap * sizeof(Vec));
        return 0;
    }
    if (v->len > 1) qsort(v->data, (size_t)v->len, sizeof(Vec), by_bytes);
    *out = *v;
    return 1;
}
static int32_t give_file(Vec *out, FILE *f) {
    if (!f) return 0;
    Vec v;
    slurp(&v, f);
    int ok = !ferror(f);
    fclose(f);
    if (ok) *out = v; else drop_text(&v);
    return ok;
}
/* Text no system call can take: a zero byte inside. */
static int has_nul(const uint8_t *p, int64_t n) { return n && memchr(p, 0, (size_t)n); }
int64_t jubo_now(void) {
#ifdef _WIN32
    return (int64_t)time(0);
#else
    struct timespec t;
    clock_gettime(CLOCK_REALTIME, &t);
    return (int64_t)t.tv_sec;
#endif
}
#ifdef _WIN32
static wchar_t *wide(const uint8_t *p, int64_t n) {
    if (n > 1 << 28 || has_nul(p, n)) return 0;
    int k = n ? MultiByteToWideChar(CP_UTF8, 0, (const char *)p, (int)n, 0, 0) : 0;
    wchar_t *w = xmalloc(((size_t)k + 1) * sizeof *w);
    if (k) MultiByteToWideChar(CP_UTF8, 0, (const char *)p, (int)n, w, k);
    w[k] = 0;
    return w;
}
static char *narrow(const wchar_t *w) {
    int k = WideCharToMultiByte(CP_UTF8, 0, w, -1, 0, 0, 0, 0);
    char *s = xmalloc((size_t)k + 1);
    WideCharToMultiByte(CP_UTF8, 0, w, -1, s, k, 0, 0);
    s[k] = 0;
    return s;
}
/* The whole path with backslashes, leaving room for a few more letters. Frees w. */
static wchar_t *full(wchar_t *w) {
    DWORD k = w && *w ? GetFullPathNameW(w, 0, 0, 0) : 0;
    wchar_t *r = k ? xmalloc(((size_t)k + 16) * sizeof *r) : 0;
    if (r && !GetFullPathNameW(w, k, r, 0)) { free(r); r = 0; }
    free(w);
    return r;
}
/* A path for file functions, which need a prefix when it is long. */
static wchar_t *wpath(const uint8_t *p, int64_t n) {
    wchar_t *w = full(wide(p, n));
    if (!w || wcslen(w) < 240 || !wcsncmp(w, L"\\\\?\\", 4) || !wcsncmp(w, L"\\\\.\\", 4)) return w;
    int net = !wcsncmp(w, L"\\\\", 2);
    wchar_t *r = xmalloc((wcslen(w) + 24) * sizeof *r);
    wcscpy(r, net ? L"\\\\?\\UNC\\" : L"\\\\?\\");
    wcscat(r, net ? w + 2 : w);
    free(w);
    return r;
}
int32_t jubo_list_dir(const uint8_t *p, int64_t n, Vec *out) {
    wchar_t *w = wpath(p, n);
    if (!w) return 0;
    size_t k = wcslen(w);
    wcscpy(w + k, w[k - 1] == L'\\' ? L"*" : L"\\*");
    WIN32_FIND_DATAW d;
    HANDLE h = FindFirstFileW(w, &d);
    DWORD e = GetLastError();
    free(w);
    Vec v = {0, 0, 0};
    /* An empty drive has no entries at all, not even "." */
    if (h == INVALID_HANDLE_VALUE) return give_names(out, &v, e == ERROR_FILE_NOT_FOUND);
    do {
        if (!wcscmp(d.cFileName, L".") || !wcscmp(d.cFileName, L"..")) continue;
        char *s = narrow(d.cFileName);
        add_name(&v, s);
        free(s);
    } while (FindNextFileW(h, &d));
    e = GetLastError();
    FindClose(h);
    return give_names(out, &v, e == ERROR_NO_MORE_FILES);
}
int32_t jubo_exists(const uint8_t *p, int64_t n) {
    wchar_t *w = wpath(p, n);
    if (!w) return 0;
    HANDLE h = CreateFileW(w, 0, FILE_SHARE_READ | FILE_SHARE_WRITE | FILE_SHARE_DELETE, 0, OPEN_EXISTING, FILE_FLAG_BACKUP_SEMANTICS, 0);
    int ok = h != INVALID_HANDLE_VALUE;
    if (ok) CloseHandle(h);
    else if (GetLastError() == ERROR_SHARING_VIOLATION || GetLastError() == ERROR_ACCESS_DENIED) ok = GetFileAttributesW(w) != INVALID_FILE_ATTRIBUTES;
    free(w);
    return ok;
}
int32_t jubo_try_read(const uint8_t *p, int64_t n, Vec *out) {
    wchar_t *w = wpath(p, n);
    FILE *f = w ? _wfopen(w, L"rb") : 0;
    free(w);
    return give_file(out, f);
}
int32_t jubo_env(const uint8_t *p, int64_t n, Vec *out) {
    if (!n || memchr(p, '=', (size_t)n)) return 0;
    wchar_t *w = wide(p, n), *b = 0;
    if (!w) return 0;
    DWORD cap = 256, k;
    int ok;
    for (;;) {
        b = xmalloc(cap * sizeof *b);
        b[0] = 0;
        SetLastError(0);
        k = GetEnvironmentVariableW(w, b, cap);
        ok = k || !GetLastError();
        if (k < cap) break;
        free(b);
        cap = k + 1;
    }
    if (ok) { char *s = narrow(b); set_text(out, s, strlen(s)); free(s); }
    free(b); free(w);
    return ok;
}
static void add_bytes(Vec *v, const char *p, int64_t n) {
    if (v->cap - v->len < n) jubo_grow(v, v->len + n, 1);
    memcpy(v->data + v->len, p, (size_t)n);
    v->len += n;
}
static int ends(const uint8_t *p, int64_t n, const char *e) { return n >= 4 && !_strnicmp((const char *)p + n - 4, e, 4); }
/* Join arguments the way C programs split them. */
static int join(Vec *o, const Vec *a, int64_t n, int exe) {
    for (int64_t i = 0; i < n; i++) {
        const uint8_t *s = a[i].data;
        int64_t k = a[i].len;
        int quote = !k;
        if (has_nul(s, k)) return 0;
        for (int64_t j = 0; j < k; j++) {
            uint8_t c = s[j];
            /* cmd.exe reads the line again for batch files, and nothing makes these safe there. */
            if (!exe && (c == '"' || c == '%' || c == '\r' || c == '\n')) return 0;
            int plain = (c >= '0' && c <= '9') || (c >= 'A' && c <= 'Z') || (c >= 'a' && c <= 'z') || strchr("-_./\\:", c);
            quote |= exe ? strchr(" \t\n\v\"", c) != 0 : !plain;
        }
        if (i) add_bytes(o, " ", 1);
        if (!quote) { add_bytes(o, (const char *)s, k); continue; }
        add_bytes(o, "\"", 1);
        int64_t back = 0;
        for (int64_t j = 0; j < k; j++) {
            if (s[j] == '"') for (int64_t m = 0; m <= back; m++) add_bytes(o, "\\", 1);
            back = s[j] == '\\' ? back + 1 : 0;
            add_bytes(o, (const char *)s + j, 1);
        }
        while (back--) add_bytes(o, "\\", 1);
        add_bytes(o, "\"", 1);
    }
    return 1;
}
static int32_t shell(const wchar_t *file, const wchar_t *args, const wchar_t *dir) {
    HRESULT com = CoInitializeEx(0, COINIT_APARTMENTTHREADED | COINIT_DISABLE_OLE1DDE);
    SHELLEXECUTEINFOW s;
    memset(&s, 0, sizeof s);
    s.cbSize = sizeof s;
    /* No message box on failure, and done before this returns: the program may end next. */
    s.fMask = SEE_MASK_FLAG_NO_UI | SEE_MASK_NOASYNC;
    s.lpFile = file; s.lpParameters = args; s.lpDirectory = dir; s.nShow = SW_SHOWNORMAL;
    flush_out();
    int ok = ShellExecuteExW(&s) != 0;
    if (SUCCEEDED(com)) CoUninitialize();
    return ok;
}
/* ShellExecute rather than CreateProcess: it also starts shortcuts and asks for administrator rights. */
int32_t jubo_run(const uint8_t *f, int64_t fn, const Vec *a, int64_t n, const uint8_t *d, int64_t dn) {
    wchar_t *file = fn ? wide(f, fn) : 0, *dir = 0, *args = 0;
    Vec line = {0, 0, 0};
    int32_t ok = 0;
    if (file && wcspbrk(file, L"/\\")) file = full(file);
    if (!file) goto end;
    if (dn) {
        dir = full(wide(d, dn));
        DWORD t = dir ? GetFileAttributesW(dir) : INVALID_FILE_ATTRIBUTES;
        if (t == INVALID_FILE_ATTRIBUTES || !(t & FILE_ATTRIBUTE_DIRECTORY)) goto end;
    }
    if (!join(&line, a, n, ends(f, fn, ".exe") || ends(f, fn, ".com"))) goto end;
    args = wide(line.data, line.len);
    if (args) ok = shell(file, args, dir);
end:
    drop_text(&line);
    free(file); free(dir); free(args);
    return ok;
}
int32_t jubo_open(const uint8_t *p, int64_t n) {
    wchar_t *w = wide(p, n);
    int32_t ok = w && shell(w, 0, 0);
    free(w);
    return ok;
}
#else
static char *path_of(const uint8_t *p, int64_t n) { return n && !has_nul(p, n) ? cstr(p, n) : 0; }
int32_t jubo_list_dir(const uint8_t *p, int64_t n, Vec *out) {
    char *name = path_of(p, n);
    DIR *d = name ? opendir(name) : 0;
    free(name);
    if (!d) return 0;
    Vec v = {0, 0, 0};
    struct dirent *e;
    while (errno = 0, e = readdir(d)) if (strcmp(e->d_name, ".") && strcmp(e->d_name, "..")) add_name(&v, e->d_name);
    int ok = !errno;
    closedir(d);
    return give_names(out, &v, ok);
}
int32_t jubo_exists(const uint8_t *p, int64_t n) {
    char *name = path_of(p, n);
    struct stat s;
    int ok = name && !stat(name, &s);
    free(name);
    return ok;
}
int32_t jubo_try_read(const uint8_t *p, int64_t n, Vec *out) {
    char *name = path_of(p, n);
    FILE *f = name ? fopen(name, "rb") : 0;
    free(name);
    return give_file(out, f);
}
int32_t jubo_env(const uint8_t *p, int64_t n, Vec *out) {
    char *name = path_of(p, n);
    const char *v = name && !strchr(name, '=') ? getenv(name) : 0;
    free(name);
    if (v) set_text(out, v, strlen(v));
    return v != 0;
}
/* Fork twice so that nobody has to collect the exit status later. A pipe that closes itself
   on a successful exec tells whether the program really started. Everything that needs
   memory happens before the fork: other threads may hold the allocator's lock. */
static int32_t spawn(const char *file, char **argv, const char *dir) {
    const char *path = strchr(file, '/') ? 0 : getenv("PATH");
    if (!path) path = strchr(file, '/') ? "" : "/bin:/usr/bin";
    char *buf = xmalloc(strlen(path) + strlen(file) + 2);
    int p[2], ok = 0;
    flush_out();
    if (pipe(p)) { free(buf); return 0; }
    fcntl(p[0], F_SETFD, FD_CLOEXEC); fcntl(p[1], F_SETFD, FD_CLOEXEC);
    pid_t kid = fork();
    if (kid == 0) {
        int w = fcntl(p[1], F_DUPFD_CLOEXEC, 3); /* out of the way of 0, 1 and 2 */
        pid_t k = w < 0 ? -1 : fork();
        if (k > 0) _exit(0);
        int null = k ? -1 : open("/dev/null", O_RDWR), why = ENOENT;
        if (null >= 0 && dup2(null, 0) >= 0 && dup2(null, 1) >= 0 && dup2(null, 2) >= 0 && (!*dir || !chdir(dir))) {
            if (null > 2) close(null);
            setpgid(0, 0); /* Ctrl+C for this program is not for that one */
            if (strchr(file, '/')) execv(file, argv);
            else for (const char *s = path;; s++) {
                size_t m = strcspn(s, ":");
                memcpy(buf, s, m);
                if (m) buf[m++] = '/';
                strcpy(buf + m, file);
                execv(buf, argv);
                if (errno != ENOENT && errno != EACCES && errno != ENOTDIR) break;
                s += strcspn(s, ":");
                if (!*s) break;
            }
            why = errno;
        }
        ssize_t r = write(w < 0 ? p[1] : w, &why, sizeof why); (void)r;
        _exit(127);
    }
    close(p[1]);
    if (kid > 0) {
        char c; ssize_t r; int st;
        while (waitpid(kid, &st, 0) < 0 && errno == EINTR) {}
        while ((r = read(p[0], &c, 1)) < 0 && errno == EINTR) {}
        ok = r == 0;
    }
    close(p[0]);
    free(buf);
    return ok;
}
int32_t jubo_run(const uint8_t *f, int64_t fn, const Vec *a, int64_t n, const uint8_t *d, int64_t dn) {
    char *file = path_of(f, fn), *dir = has_nul(d, dn) ? 0 : cstr(d, dn);
    char **argv = xmalloc(((size_t)n + 2) * sizeof *argv);
    int ok = file && dir;
    /* A path is looked up from the current folder, not from dir. */
    if (ok && file[0] != '/' && strchr(file, '/')) {
        char *here = getcwd(0, 0);
        if (here) {
            char *t = xmalloc(strlen(here) + strlen(file) + 2);
            strcpy(t, here); strcat(t, "/"); strcat(t, file);
            free(file); file = t;
        } else ok = 0;
        free(here);
    }
    argv[0] = file;
    for (int64_t i = 0; i < n; i++) { argv[i + 1] = has_nul(a[i].data, a[i].len) ? 0 : cstr(a[i].data, a[i].len); ok &= argv[i + 1] != 0; }
    argv[n + 1] = 0;
    if (ok) ok = spawn(file, argv, dir);
    for (int64_t i = 0; i < n; i++) free(argv[i + 1]);
    free(argv); free(file); free(dir);
    return ok;
}
int32_t jubo_open(const uint8_t *p, int64_t n) {
    char *u = path_of(p, n);
#ifdef __APPLE__
    char *argv[] = {"open", u, 0};
#else
    char *argv[] = {"xdg-open", u, 0};
#endif
    int32_t ok = u && spawn(argv[0], argv, "");
    free(u);
    return ok;
}
#endif
double jubo_clock(void) {
#ifdef _WIN32
    LARGE_INTEGER f, c;
    QueryPerformanceFrequency(&f); QueryPerformanceCounter(&c);
    return (double)c.QuadPart / (double)f.QuadPart;
#else
    struct timespec t;
    clock_gettime(CLOCK_MONOTONIC, &t);
    return (double)t.tv_sec + (double)t.tv_nsec * 1e-9;
#endif
}

/* ---- parallel loops: a pool that hands out ranges ---- */
typedef void (*Body)(void *, int64_t, int64_t);
static struct { Body f; void *ctx; int64_t next, hi, step; int gen, busy, n; } job;
static _Thread_local int in_par;
#ifdef _WIN32
static CRITICAL_SECTION mu; static CONDITION_VARIABLE cv_go, cv_done;
#define LOCK() EnterCriticalSection(&mu)
#define UNLOCK() LeaveCriticalSection(&mu)
#define WAIT(c) SleepConditionVariableCS(&c, &mu, INFINITE)
#define WAKE(c) WakeAllConditionVariable(&c)
#else
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER; static pthread_cond_t cv_go = PTHREAD_COND_INITIALIZER, cv_done = PTHREAD_COND_INITIALIZER;
#define LOCK() pthread_mutex_lock(&mu)
#define UNLOCK() pthread_mutex_unlock(&mu)
#define WAIT(c) pthread_cond_wait(&c, &mu)
#define WAKE(c) pthread_cond_broadcast(&c)
#endif
static void drain(void) {
    for (;;) {
        LOCK();
        int64_t a = job.next;
        if (a >= job.hi) { UNLOCK(); return; }
        int64_t b = job.hi - a > job.step ? a + job.step : job.hi;
        job.next = b;
        Body f = job.f; void *c = job.ctx;
        UNLOCK();
        f(c, a, b);
    }
}
static void worker(void) {
    in_par = 1;
    int seen = 0;
    LOCK();
    for (;;) {
        while (job.gen == seen) WAIT(cv_go);
        seen = job.gen;
        UNLOCK();
        drain();
        LOCK();
        if (--job.busy == 0) WAKE(cv_done);
    }
}
#ifdef _WIN32
static DWORD WINAPI worker_w(void *p) { (void)p; worker(); return 0; }
#else
static void guard_stack(void);
static void *worker_p(void *p) { (void)p; guard_stack(); worker(); return 0; }
#endif
static void start_pool(void) {
    int n;
#ifdef _WIN32
    SYSTEM_INFO si; GetSystemInfo(&si); n = (int)si.dwNumberOfProcessors;
#else
    n = (int)sysconf(_SC_NPROCESSORS_ONLN);
#endif
    char *e = getenv("JUBO_THREADS");
    if (e && atoi(e) > 0) n = atoi(e);
    if (n > 256) n = 256;
    int made = 0;
    for (int i = 1; i < n; i++) {
#ifdef _WIN32
        HANDLE h = CreateThread(0, (SIZE_T)64 << 20, worker_w, 0, STACK_SIZE_PARAM_IS_A_RESERVATION, 0);
        if (!h) break;
        CloseHandle(h);
#else
        pthread_attr_t a; pthread_t t;
        pthread_attr_init(&a);
        pthread_attr_setstacksize(&a, (size_t)64 << 20);
        if (pthread_create(&t, &a, worker_p, 0)) break;
        pthread_detach(t);
#endif
        made++;
    }
    job.n = made + 1;
}
void jubo_par(Body f, void *ctx, int64_t lo, int64_t hi) {
    if (lo >= hi) return;
    if (in_par) { f(ctx, lo, hi); return; }
    if (!job.n) start_pool();
    uint64_t total = (uint64_t)hi - (uint64_t)lo;
    if (job.n == 1 || total == 1) { in_par = 1; f(ctx, lo, hi); in_par = 0; return; }
    LOCK();
    job.f = f; job.ctx = ctx; job.next = lo; job.hi = hi;
    uint64_t step = total / ((uint64_t)job.n * 8);
    job.step = step ? (int64_t)step : 1;
    job.busy = job.n - 1;
    job.gen++;
    WAKE(cv_go);
    UNLOCK();
    in_par = 1;
    drain();
    in_par = 0;
    LOCK();
    while (job.busy) WAIT(cv_done);
    UNLOCK();
}

/* ---- start: a large guarded stack, and a message when it runs out ---- */
static const char SO[] = "멈춤: 함수 호출이 너무 깊음 (스택 넘침)\n";
#ifdef _WIN32
static LONG WINAPI on_fault(EXCEPTION_POINTERS *e) {
    if (e->ExceptionRecord->ExceptionCode == EXCEPTION_STACK_OVERFLOW) {
        DWORD w;
        if (outn) WriteFile(GetStdHandle(STD_OUTPUT_HANDLE), outb, (DWORD)outn, &w, 0);
        WriteFile(GetStdHandle(STD_ERROR_HANDLE), SO, sizeof SO - 1, &w, 0);
        TerminateProcess(GetCurrentProcess(), 101);
    }
    return EXCEPTION_CONTINUE_SEARCH;
}
static volatile int finished;
static DWORD WINAPI start(void *p) { (void)p; ULONG g = 65536; SetThreadStackGuarantee(&g); jubo_main(); flush_out(); finished = 1; return 0; }
/* main's own argv is in the PC's old code page, which loses letters, and may have * expanded. */
static void wide_args(void) {
    int n;
    wchar_t **w = CommandLineToArgvW(GetCommandLineW(), &n);
    if (!w) return;
    char **v = xmalloc(((size_t)n + 1) * sizeof *v);
    for (int i = 0; i < n; i++) v[i] = narrow(w[i]);
    v[n] = 0;
    LocalFree(w);
    g_argc = n; g_argv = v;
}
int main(int argc, char **argv) {
    g_argc = argc; g_argv = argv;
    InitializeCriticalSection(&trap_mu); InitializeCriticalSection(&mu);
    InitializeConditionVariable(&cv_go); InitializeConditionVariable(&cv_done);
    _setmode(_fileno(stdout), _O_BINARY); _setmode(_fileno(stdin), _O_BINARY);
    SetConsoleOutputCP(CP_UTF8);
    wide_args();
    AddVectoredExceptionHandler(1, on_fault);
    HANDLE h = CreateThread(0, (SIZE_T)1 << 30, start, 0, STACK_SIZE_PARAM_IS_A_RESERVATION, 0);
    if (!h) { start(0); return 0; }
    WaitForSingleObject(h, INFINITE);
    return finished ? 0 : 101;
}
#else
static void on_fault(int sig, siginfo_t *si, void *u) {
    (void)si; (void)u;
    if (outn) { ssize_t r = write(1, outb, outn); (void)r; }
    ssize_t r = write(2, SO, sizeof SO - 1); (void)r; (void)sig;
    _exit(101);
}
static void guard_stack(void) {
    stack_t ss; memset(&ss, 0, sizeof ss);
    static _Thread_local char alt[65536];
    ss.ss_size = sizeof alt; ss.ss_sp = alt;
    sigaltstack(&ss, 0);
}
static void *start(void *p) { (void)p; guard_stack(); jubo_main(); flush_out(); return 0; }
int main(int argc, char **argv) {
    g_argc = argc; g_argv = argv;
    struct sigaction sa; memset(&sa, 0, sizeof sa);
    sa.sa_sigaction = on_fault; sa.sa_flags = SA_SIGINFO | SA_ONSTACK;
    sigaction(SIGSEGV, &sa, 0); sigaction(SIGBUS, &sa, 0);
    pthread_attr_t a; pthread_t t;
    pthread_attr_init(&a);
    if (pthread_attr_setstacksize(&a, (size_t)1 << 30) || pthread_create(&t, &a, start, 0)) { start(0); return 0; }
    pthread_join(t, 0);
    return 0;
}
#endif
