#define _GNU_SOURCE
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <pthread.h>

#include <stdint.h>
#include <stdatomic.h>
#include <time.h>

static const char itoa64[] = "./0123456789ABCDEFGHIJKLMNOPQRSTUVWXYZabcdefghijklmnopqrstuvwxyz";

static void encode64(const unsigned char *in, char *out) {
    int i = 0, o = 0;
    while (1) {
        int value = in[i]; i++;
        out[o++] = itoa64[value & 0x3f];
        if (i < 16) value |= in[i] << 8;
        out[o++] = itoa64[(value >> 6) & 0x3f];
        if (i >= 16) break;
        i++;
        if (i < 16) value |= in[i] << 16;
        out[o++] = itoa64[(value >> 12) & 0x3f];
        if (i >= 16) break;
        i++;
        out[o++] = itoa64[(value >> 18) & 0x3f];
        if (i >= 16) break;
    }
    out[o] = 0;
}


#include <math.h>
static uint32_t MD5_K[64];
static const int MD5_S[64] = {
 7,12,17,22,7,12,17,22,7,12,17,22,7,12,17,22,
 5,9,14,20,5,9,14,20,5,9,14,20,5,9,14,20,
 4,11,16,23,4,11,16,23,4,11,16,23,4,11,16,23,
 6,10,15,21,6,10,15,21,6,10,15,21,6,10,15,21
};
static void md5_init_k(void){ for(int i=0;i<64;i++) MD5_K[i]=(uint32_t)(fabs(sin((double)(i+1)))*4294967296.0); }
static inline uint32_t rotl32(uint32_t x,int n){ return (x<<n)|(x>>(32-n)); }
static inline void md5_block(uint32_t st[4], const unsigned char *p){
  uint32_t M[16];
  memcpy(M, p, 64);
  uint32_t a=st[0], b=st[1], c=st[2], d=st[3];
  for(int i=0;i<64;i++){
    uint32_t f; int g;
    if(i<16){ f=(b&c)|(~b&d); g=i; }
    else if(i<32){ f=(d&b)|(~d&c); g=(5*i+1)&15; }
    else if(i<48){ f=b^c^d; g=(3*i+5)&15; }
    else { f=c^(b|~d); g=(7*i)&15; }
    uint32_t tmp=d; d=c; c=b;
    b = b + rotl32(a + f + MD5_K[i] + M[g], MD5_S[i]);
    a = tmp;
  }
  st[0]+=a; st[1]+=b; st[2]+=c; st[3]+=d;
}
static void md5_bytes(unsigned char out[16], const unsigned char *msg, int len){
  unsigned char blk[128];
  int n = (len < 56) ? 1 : 2;
  memset(blk, 0, n*64);
  memcpy(blk, msg, len);
  blk[len] = 0x80;
  uint64_t bits = (uint64_t)len * 8;
  memcpy(blk + n*64 - 8, &bits, 8);
  uint32_t st[4] = {0x67452301u, 0xefcdab89u, 0x98badcfeu, 0x10325476u};
  md5_block(st, blk);
  if(n==2) md5_block(st, blk+64);
  memcpy(out, st, 16);
}

static inline int phpass_check(const char *hash, const char *pw, int pwlen) {
    const char *p = strchr(itoa64, hash[3]);
    if (!p) return 0;
    int count = 1 << (p - itoa64);
    if (pwlen > 90) return 0;
    unsigned char buf[16 + 256];
    unsigned char msg[16+256];
    memcpy(msg, hash + 4, 8);
    memcpy(msg + 8, pw, pwlen);
    md5_bytes(buf, msg, 8 + pwlen);
    memcpy(buf + 16, pw, pwlen);
    int blen = 16 + pwlen;
    for (int i = 0; i < count; i++) {
        md5_bytes(buf, buf, blen);
    }
    char enc[32];
    encode64(buf, enc);
    return memcmp(hash + 12, enc, 22) == 0;
}

typedef struct {
    char login[96];
    char email[160];
    char hash[40];
    char display[160];
} User;

static User *users = NULL;
static long nusers = 0;
static _Atomic long next_user = 0;
static pthread_mutex_t outmtx = PTHREAD_MUTEX_INITIALIZER;
static FILE *hitf = NULL;
static _Atomic long checks = 0;

static void emit_hit(const User *u, const char *pw) {
    pthread_mutex_lock(&outmtx);
    printf("MATCH\t%s\t%s\t%s\t%s\n", u->login, u->email, u->hash, pw);
    fflush(stdout);
    if (hitf) { fprintf(hitf, "MATCH\t%s\t%s\t%s\t%s\n", u->login, u->email, u->hash, pw); fflush(hitf); }
    pthread_mutex_unlock(&outmtx);
}

static int try_pw(const User *u, const char *pw) {
    int l = strlen(pw);
    if (l == 0 || l > 250) return 0;
    atomic_fetch_add(&checks, 1);
    if (phpass_check(u->hash, pw, l)) { emit_hit(u, pw); return 1; }
    return 0;
}

static void lowercpy(char *d, const char *s, int n) {
    int i = 0;
    for (; i < n && s[i]; i++) d[i] = (s[i] >= 'A' && s[i] <= 'Z') ? s[i] + 32 : s[i];
    d[i] = 0;
}

/* build bases for a user, then apply suffix list */
static int rules_for_user(const User *u, int level) {
    char bases[32][96];
    int nb = 0;
    char lg[96], em[160], disp[160];
    lowercpy(lg, u->login, 95);
    /* email local part */
    char *at = strchr(u->email, '@');
    int el = at ? (int)(at - u->email) : (int)strlen(u->email);
    if (el > 95) el = 95;
    lowercpy(em, u->email, el);
    lowercpy(disp, u->display, 159);

    char *toks[8]; int nt = 0;
    { char *save = NULL; char *t = strtok_r(disp, " ,", &save);
      while (t && nt < 8) { toks[nt++] = t; t = strtok_r(NULL, " ,", &save); } }

    strncpy(bases[nb++], lg, 95);
    if (strcmp(em, lg) != 0) strncpy(bases[nb++], em, 95);
    if (u->login[0] >= 'a' && u->login[0] <= 'z') { /* capitalized login */
        char c[96]; strncpy(c, u->login, 95); c[0] -= 32; strncpy(bases[nb++], c, 95);
    }
    if (nt >= 2) {
        char f[64]; int fl = strlen(toks[0]); if (fl > 60) fl = 60;
        strncpy(f, toks[0], fl); f[fl] = 0;
        char l[64]; int ll = strlen(toks[nt-1]); if (ll > 60) ll = 60;
        strncpy(l, toks[nt-1], ll); l[ll] = 0;
        char comb[96];
        strncpy(bases[nb++], f, 95);
        strncpy(bases[nb++], l, 95);
        snprintf(comb, sizeof(comb), "%s%s", f, l); strncpy(bases[nb++], comb, 95);
        snprintf(comb, sizeof(comb), "%s.%s", f, l); strncpy(bases[nb++], comb, 95);
        snprintf(comb, sizeof(comb), "%c%s", f[0], l); strncpy(bases[nb++], comb, 95);
        snprintf(comb, sizeof(comb), "%s%c", f, l[0]); strncpy(bases[nb++], comb, 95);
        snprintf(comb, sizeof(comb), "%s_%s", f, l); strncpy(bases[nb++], comb, 95);
        if (level >= 2) {
            snprintf(comb, sizeof(comb), "%s%s", l, f); strncpy(bases[nb++], comb, 95);
            /* capitalized forms */
            if (f[0] >= 'a' && f[0] <= 'z') { char c[96]; strncpy(c, f, 95); c[0] -= 32; strncpy(bases[nb++], c, 95); }
            if (l[0] >= 'a' && l[0] <= 'z') { char c[96]; strncpy(c, l, 95); c[0] -= 32; strncpy(bases[nb++], c, 95); }
            char cf[96]; snprintf(cf, sizeof(cf), "%s%s", f, l); if (cf[0] >= 'a' && cf[0] <= 'z') { char c[96]; strncpy(c, cf, 95); c[0] -= 32; strncpy(bases[nb++], c, 95); }
        }
    }

    static const char *suf1[] = { "", "1", "123", "!", "2024", "2025", "2026", "2023", "2022", "2021", "2020", "12", "1234", "12345", "123456" };
    static const char *suf2[] = { "", "1", "12", "123", "1234", "12345", "123456", "!", "!!", "1!", "2024", "2025", "2026", "2023", "2022", "2021", "2020", "2019", "2018", "2017", "2016", "2015", "0", "01", "00", "#", "@", "11", "22", "88", "99", "77", "66" };
    const char **sufs = (level >= 2) ? suf2 : suf1;
    int nsuf = (level >= 2) ? (int)(sizeof(suf2)/sizeof(suf2[0])) : (int)(sizeof(suf1)/sizeof(suf1[0]));

    for (int b = 0; b < nb; b++) {
        int bl = strlen(bases[b]);
        if (bl == 0 || bl > 80) continue;
        for (int s = 0; s < nsuf; s++) {
            char cand[128];
            snprintf(cand, sizeof(cand), "%s%s", bases[b], sufs[s]);
            if (try_pw(u, cand)) return 1;
        }
    }
    /* level>=2: a couple of multi-token extras */
    if (level >= 2 && nt >= 2) {
        char cand[128];
        snprintf(cand, sizeof(cand), "%s.%s%d", toks[0], toks[nt-1], 1); try_pw(u, cand);
    }
    return 0;
}

static void *rules_worker(void *arg) {
    int level = (int)(intptr_t)arg;
    for (;;) {
        long base = atomic_fetch_add(&next_user, 64);
        if (base >= nusers) break;
        long end = base + 64; if (end > nusers) end = nusers;
        for (long i = base; i < end; i++) {
            rules_for_user(&users[i], level);
        }
    }
    return NULL;
}

static char **words = NULL;
static long nwords = 0;
static _Atomic long next_word = 0;

static void *words_worker(void *arg) {
    (void)arg;
    for (;;) {
        long wi = atomic_fetch_add(&next_word, 1);
        if (wi >= nwords) break;
        const char *w = words[wi];
        int wl = strlen(w);
        if (wl == 0) continue;
        for (long i = 0; i < nusers; i++) {
            if (phpass_check(users[i].hash, w, wl)) {
                pthread_mutex_lock(&outmtx);
                printf("MATCH\t%s\t%s\t%s\t%s\n", users[i].login, users[i].email, users[i].hash, w);
                fflush(stdout);
                if (hitf) { fprintf(hitf, "MATCH\t%s\t%s\t%s\t%s\n", users[i].login, users[i].email, users[i].hash, w); fflush(hitf); }
                pthread_mutex_unlock(&outmtx);
            }
            atomic_fetch_add(&checks, 1);
        }
    }
    return NULL;
}

int main(int argc, char **argv) {
    md5_init_k();

    if (argc >= 3 && strcmp(argv[2], "selftest") == 0) {
        unsigned char o[16];
        md5_bytes(o, (const unsigned char*)"abc", 3);
        for (int i=0;i<16;i++) printf("%02x", o[i]);
        printf("\n");
        printf("match=%d\n", phpass_check("$P$Babcdefgh9vwxDLlZaq2.uhm8AhHTg1", "test1234", 8));
        printf("nomatch=%d\n", phpass_check("$P$BvWf8NNH64w9.O2BgYQOZBGWppuk8S1", "wrongpw", 7));
        return 0;
    }
    if (argc < 2) { fprintf(stderr, "usage\n"); return 1; }
    if (argc >= 4 && strcmp(argv[3], "selftest") == 0) { /* allow: prog x x selftest */ }

    const char *ufile = argv[1];
    const char *mode = argv[2];
    FILE *f = fopen(ufile, "r");
    if (!f) { perror("users"); return 1; }
    long cap = 400000;
    users = malloc(cap * sizeof(User));
    char line[1024];
    while (fgets(line, sizeof(line), f)) {
        char *nl = strchr(line, '\n'); if (nl) *nl = 0;
        char *t1 = strchr(line, '\t'); if (!t1) continue;
        *t1 = 0;
        char *t2 = strchr(t1 + 1, '\t'); if (!t2) continue;
        *t2 = 0;
        char *t3 = strchr(t2 + 1, '\t'); if (!t3) continue;
        *t3 = 0;
        if (nusers >= cap) break;
        User *u = &users[nusers];
        snprintf(u->login, sizeof(u->login), "%s", line);
        snprintf(u->email, sizeof(u->email), "%s", t1 + 1);
        snprintf(u->hash, sizeof(u->hash), "%s", t2 + 1);
        snprintf(u->display, sizeof(u->display), "%s", t3 + 1);
        nusers++;
    }
    fclose(f);
    fprintf(stderr, "users=%ld\n", nusers);
    hitf = fopen("hits.txt", "a");

    int threads = 16;
    if (strcmp(mode, "rules") == 0) {
        int level = argc > 3 ? atoi(argv[3]) : 1;
        if (argc > 4) threads = atoi(argv[4]);
        pthread_t th[128];
        for (int i = 0; i < threads; i++) pthread_create(&th[i], NULL, rules_worker, (void*)(intptr_t)level);
        time_t t0 = time(NULL);
        for (;;) {
            sleep(15);
            long nu = atomic_load(&next_user);
            fprintf(stderr, "progress users=%ld/%ld checks=%ld elapsed=%lds\n", nu > nusers ? nusers : nu, nusers, atomic_load(&checks), (long)(time(NULL) - t0));
            if (nu >= nusers) break;
        }
        for (int i = 0; i < threads; i++) pthread_join(th[i], NULL);
    } else if (strcmp(mode, "words") == 0) {
        if (argc < 4) { fprintf(stderr, "need wordfile\n"); return 1; }
        const char *wfile = argv[3];
        long maxw = argc > 4 ? atol(argv[4]) : 0;
        if (argc > 5) threads = atoi(argv[5]);
        FILE *wf = fopen(wfile, "r");
        if (!wf) { perror("words"); return 1; }
        long capw = maxw > 0 ? maxw + 10 : 20000000;
        words = malloc(capw * sizeof(char*));
        char wb[1024];
        while (fgets(wb, sizeof(wb), wf)) {
            if (maxw > 0 && nwords >= maxw) break;
            char *nl = strchr(wb, '\n'); if (nl) *nl = 0;
            int L = strlen(wb);
            if (L == 0) continue;
            char *cp = malloc(L + 1); memcpy(cp, wb, L + 1);
            words[nwords++] = cp;
        }
        fclose(wf);
        fprintf(stderr, "words=%ld threads=%d\n", nwords, threads);
        pthread_t th[128];
        for (int i = 0; i < threads; i++) pthread_create(&th[i], NULL, words_worker, NULL);
        time_t t0 = time(NULL);
        for (;;) {
            sleep(15);
            long nw = atomic_load(&next_word);
            fprintf(stderr, "progress words=%ld/%ld checks=%ld elapsed=%lds\n", nw > nwords ? nwords : nw, nwords, atomic_load(&checks), (long)(time(NULL) - t0));
            if (nw >= nwords) break;
        }
        for (int i = 0; i < threads; i++) pthread_join(th[i], NULL);
    } else {
        fprintf(stderr, "unknown mode\n"); return 1;
    }
    if (hitf) fclose(hitf);
    fprintf(stderr, "DONE checks=%ld\n", atomic_load(&checks));
    return 0;
}
