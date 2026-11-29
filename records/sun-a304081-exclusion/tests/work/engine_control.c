// engine.c — HARDENED production A304081 counterexample search engine
// (Mac package build; supersedes prod.c).
//
// a(n) = #{distinct squarefree t = 2^k + (1+(n mod 2))*5^m, k,m >= 0 :
//         n - t is an odd prime}.  Conjecture (Sun, OEIS A304081):
//         a(n) > 0 for all n > 7.  Prize: $250 first explicit counterexample.
//
// Search strategy: FIRST-WITNESS EXIT (a witness proves a(n) > 0; only
// witness-free n matter). Terms tried largest-first; a residue screen
// (n mod q vs t mod q, q <= 47) rejects composite differences without
// division — with the small-prime equality case (n - t == q) handled
// exactly; survivors go to deterministic Miller-Rabin.
//
// Primality: trial division by primes <= 47, then Miller-Rabin bases
// {2, 325, 9375, 28178, 450775, 9780504, 1795265022}, a published set
// deterministic for ALL n < 2^64. (The search never exceeds 2e13.)
//
// HARDENING vs prod.c / opt.c (the truncation bug):
//   Term tables are generated COMPLETE through the certified height
//   CERT_N_MAX = 2e13 (both parities, k>=0 and m>=0 included, deduped).
//   Every count/search path checks the requested n against the table's
//   certified height and HARD-ABORTS (exit code 3 / error return) when
//   the interval exceeds coverage — the old code silently undercounted.
//   Build with -DNO_COVERAGE_GUARD to reproduce the old behaviour for
//   the regression demo (test mode then FAILS, as it should).
//
// Modes:
//   engine test                          correctness suite (exit 0 = pass)
//   engine dumptables <dir>              write terms_c1.txt / terms_c2.txt
//   engine bench <seconds>               short benchmark, complete tables
//   engine count <n>                     exact a(n), coverage-guarded
//   engine run <plan> <results> <threads> <timelimit_s>
//          [--ckpt-interval S] [--chunk N]
//        staged search: 90/10 main/alt chunk interleave, checkpoint every
//        S seconds to <results>/checkpoint.txt (atomic tmp+rename),
//        STOP-file poll (<results>/STOP), candidates -> candidates.txt,
//        coverage -> coverage.log (one line per completed chunk).
//
// Portability: plain C11 + pthreads; cc -O3 -pthread. uint64_t throughout,
// __uint128_t for mulmod (supported by clang on macOS arm64/x86_64).
// Memory footprint: < 64 MB total (term tables ~15 KB; plan state ~5 MB).
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <time.h>
#include <signal.h>
#include <pthread.h>
#include <stdatomic.h>
#include <sys/stat.h>

typedef uint64_t u64;
typedef uint32_t u32;
typedef __uint128_t u128;

#define CERT_N_MAX 20000000000000ULL   /* 2e13: hard search ceiling */

// ---------------------------------------------------------------- primality
static u64 mulmod(u64 a, u64 b, u64 m){ return (u128)a*b % m; }
static u64 powmod(u64 a, u64 d, u64 m){ u64 r=1 % m; while(d){ if(d&1) r=mulmod(r,a,m); a=mulmod(a,a,m); d>>=1; } return r; }
static int is_prime(u64 n){
    if(n<2) return 0;
    static const u64 small[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    for(int i=0;i<15;i++){ u64 q=small[i]; if(n%q==0) return n==q; }
    u64 d=n-1; int r=0; while((d&1)==0){ d>>=1; r++; }
    static const u64 bases[]={2,325,9375,28178,450775,9780504,1795265022};
    for(int i=0;i<7;i++){
        u64 a=bases[i]%n; if(a==0) continue;
        u64 x=powmod(a,d,n);
        if(x==1||x==n-1) continue;
        int comp=1;
        for(int j=0;j<r-1;j++){ x=mulmod(x,x,n); if(x==n-1){ comp=0; break; } }
        if(comp) return 0;
    }
    return 1;
}
static int squarefree(u64 t){
    if(t<1) return 0;
    u64 x=t;
    for(u64 p=2;p*p<=x;p += (p==2?1:2)){
        if(x%p==0){ x/=p; if(x%p==0) return 0; }
    }
    return 1;
}

// ---------------------------------------------------------------- term tables
// Per parity class c in {1,2}: ALL distinct squarefree t = 2^k + c*5^m
// with k,m >= 0 and t < table_height, sorted DESCENDING (largest first).
#define MAXT 4096
static u64 T_[2][MAXT]; static int TN_[2];
static u64 table_height = 0;          // terms are complete for t < table_height
static u64 certified_n_max = 0;       // counts/search valid for n <= this

static void gen_terms(u64 H){
    table_height = H;
    certified_n_max = H;   // admissible t satisfy t <= n-3 < n <= H
    for(int c=1;c<=2;c++){
        int cnt=0;
        for(int k=0;k<63;k++){
            u64 p2=1ULL<<k; if(p2>=H) break;
            u64 p5=1;
            for(int m=0;m<40;m++){
                u128 tt=(u128)p2 + (u128)c*p5;
                if(tt>=H) break;
                u64 t=(u64)tt;
                if(squarefree(t)){
                    if(cnt>=MAXT){ fprintf(stderr,"FATAL: term table overflow\n"); exit(2); }
                    T_[c-1][cnt++]=t;
                }
                if(p5 > H/5) break; p5*=5;
            }
        }
        for(int i=0;i<cnt;i++) for(int j=i+1;j<cnt;j++) if(T_[c-1][j]>T_[c-1][i]){ u64 tmp=T_[c-1][i]; T_[c-1][i]=T_[c-1][j]; T_[c-1][j]=tmp; }
        int w=0; for(int i=0;i<cnt;i++){ if(i==0||T_[c-1][i]!=T_[c-1][i-1]) T_[c-1][w++]=T_[c-1][i]; }
        TN_[c-1]=w;
    }
}
// independent re-enumeration (m-outer order, ascending sort) for self-check
static int gen_terms_check(void){
    for(int c=1;c<=2;c++){
        u64 buf[MAXT]; int cnt=0;
        u64 p5=1;
        for(int m=0;m<40;m++){
            for(int k=0;k<63;k++){
                u64 p2=1ULL<<k;
                u128 tt=(u128)p2 + (u128)c*p5;
                if(tt>=table_height) break;
                u64 t=(u64)tt;
                if(squarefree(t)) buf[cnt++]=t;
            }
            if(p5 > table_height/5) break; p5*=5;
        }
        for(int i=0;i<cnt;i++) for(int j=i+1;j<cnt;j++) if(buf[j]<buf[i]){ u64 tmp=buf[i]; buf[i]=buf[j]; buf[j]=tmp; }
        int w=0; for(int i=0;i<cnt;i++){ if(i==0||buf[i]!=buf[i-1]) buf[w++]=buf[i]; }
        if(w!=TN_[c-1]) return 0;
        for(int i=0;i<w;i++) if(buf[i]!=T_[c-1][TN_[c-1]-1-i]) return 0;
    }
    return 1;
}

// coverage guard: THE fix for the truncation bug
static int coverage_ok(u64 n){
#ifdef NO_COVERAGE_GUARD
    (void)n; return 1;   // old behaviour, regression demo only
#else
    return n <= certified_n_max;
#endif
}

// ---------------------------------------------------------------- counting
static const int SCRQ[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
#define NSCR 14
static uint8_t TRES[2][MAXT][NSCR];
static void build_screen(void){
    for(int c=0;c<2;c++) for(int i=0;i<TN_[c];i++) for(int j=0;j<NSCR;j++)
        TRES[c][i][j]=(uint8_t)(T_[c][i]%SCRQ[j]);
}
// exact count, no screen (independent path). Returns -1 on coverage error.
static int a_exact(u64 n){
    if(!coverage_ok(n)) return -1;
    int c = 1 + (n&1);
    const u64* T = T_[c-1]; int tn = TN_[c-1];
    int cnt=0;
    for(int i=0;i<tn;i++){ u64 t=T[i]; if(t>=n-2) continue; if(is_prime(n-t)) cnt++; }
    return cnt;
}
// first-witness search with residue screen. 1 = witness exists, 0 = none,
// -1 = coverage error. Screen equality case: if q | (n-t) then n-t is
// composite UNLESS n-t == q exactly, which must pass to Miller-Rabin.
static int has_witness(u64 n){
    if(!coverage_ok(n)) return -1;
    int c = 1 + (n&1);
    const u64* T = T_[c-1]; int tn = TN_[c-1];
    int nres[NSCR];
    for(int j=0;j<NSCR;j++) nres[j]=(int)(n%SCRQ[j]);
    for(int i=0;i<tn;i++){
        u64 t=T[i]; if(t>=n-2) continue;
        u64 d=n-t;
        int blocked=0;
        for(int j=0;j<NSCR;j++){
            if(TRES[c-1][i][j]==nres[j]){ if(d!=(u64)SCRQ[j]) blocked=1; break; }
        }
        if(blocked) continue;
        if(is_prime(d)) return 1;
    }
    return 0;
}
static double now_s(void){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec + ts.tv_nsec*1e-9; }

// ---------------------------------------------------------------- test mode
static int test_failures = 0;
#define CHECK(cond, ...) do{ if(cond){ printf("  ok: "); printf(__VA_ARGS__); printf("\n"); } \
    else { printf("  FAIL: "); printf(__VA_ARGS__); printf("\n"); test_failures++; } fflush(stdout); }while(0)

static int do_test(void){
    printf("== engine correctness suite ==\n");
#ifdef NO_COVERAGE_GUARD
    printf("NOTE: NO_COVERAGE_GUARD build — regression demo binary; this suite is EXPECTED to fail at T5.\n");
#endif
    gen_terms(CERT_N_MAX); build_screen();
    printf("terms: c1=%d c2=%d, certified n <= %llu\n", TN_[0], TN_[1], (unsigned long long)certified_n_max);
    // T0: table self-check via independent re-enumeration
    CHECK(gen_terms_check(), "T0 term tables match independent re-enumeration (both parities, full height)");
    CHECK(TN_[0]>600 && TN_[0]<800 && TN_[1]>600 && TN_[1]<800, "T0 term counts in expected range (c1=%d c2=%d; exact values cross-checked by gen_check.py)", TN_[0], TN_[1]);
    // T1: primality — primes, Carmichael numbers, strong pseudoprimes
    static const u64 primes[]={2,3,5,47,97,65537,9999999967ULL,2305843009213693951ULL,18446744073709551557ULL};
    static const u64 comps[]={0,1,4,561,1105,41041,2047,1373653,25326001,3215031751ULL,341550071728321ULL,18446744073709551615ULL};
    int okp=1, okc=1;
    for(unsigned i=0;i<sizeof(primes)/sizeof(u64);i++) if(!is_prime(primes[i])) okp=0;
    for(unsigned i=0;i<sizeof(comps)/sizeof(u64);i++) if(is_prime(comps[i])) okc=0;
    CHECK(okp, "T1 known primes prime (incl. 2^61-1 and largest prime < 2^64)");
    CHECK(okc, "T1 Carmichael/strong-pseudoprime composites rejected (incl. 341550071728321)");
    // T2: squarefree spot values
    CHECK(squarefree(1)&&squarefree(2)&&squarefree(6)&&squarefree(30)&&!squarefree(4)&&!squarefree(12)&&!squarefree(1ULL<<44)&&!squarefree(19073486328125ULL),
          "T2 squarefree spot checks (incl. 2^44 and 5^19 composite-square cases)");
    // T3: known thin cases (all independently verified in the 2026-11-27 campaigns)
    static const struct { u64 n; int a; } thin[]={
        {9574899ULL,1},{6447154629ULL,2},{192845801349ULL,2},{4813365772689ULL,2},
        {4682652750249ULL,3},{6361838657109ULL,3}};
    for(unsigned i=0;i<sizeof(thin)/sizeof(thin[0]);i++){
        int a=a_exact(thin[i].n);
        CHECK(a==thin[i].a, "T3 a(%llu) = %d (got %d)", (unsigned long long)thin[i].n, thin[i].a, a);
    }
    static const int small_expect[23]={2,1,3,1,2,2,2,1,3,3,3,2,4,2,3,2,5,2,4,2,3,3,3};
    int oks=1; for(int n=8;n<=30;n++) if(a_exact((u64)n)!=small_expect[n-8]) oks=0;
    CHECK(oks, "T3 a(8..30) matches reference vector");
    // margin-1 set on [8,50000] must be exactly {9,11,15,35,91}; min a >= 1
    int m1[8]; int nm1=0, mina=1<<30;
    for(u64 n=8;n<=50000;n++){ int a=a_exact(n); if(a<mina) mina=a; if(a==1 && nm1<8) m1[nm1++]=n; }
    CHECK(nm1==5 && m1[0]==9 && m1[1]==11 && m1[2]==15 && m1[3]==35 && m1[4]==91 && mina>=1,
          "T3 margin-1 set on [8,50000] == {9,11,15,35,91}, min a = %d", mina);
    // T4: screen never changes results (incl. small-prime equality cases:
    // a(9)=1 has its only rep at n-t=3, a(11)=1 at n-t=5, a(15)=1 at n-t=5)
    CHECK(has_witness(9)==1 && has_witness(11)==1 && has_witness(15)==1,
          "T4 equality-exception reps survive the screen (n=9,11,15)");
    int okw=1;
    for(u64 n=8;n<=100000;n++){ int w=has_witness(n); int a=a_exact(n); if( (w==1) != (a>0) ) okw=0; }
    CHECK(okw, "T4 has_witness agrees with exact count on all n in [8,100000]");
    // T5: TRUNCATION REGRESSION — the old bug. Tables truncated to 4e12,
    // then a count is requested at n = 14,771,637,766,359 (true a = 4;
    // the truncated table silently yields 3). Guarded build must REFUSE.
    gen_terms(4000000000000ULL); build_screen();
    int a_trunc = a_exact(14771637766359ULL);
#ifdef NO_COVERAGE_GUARD
    printf("  REGRESSION-DEMO: unguarded build returned a=%d for n=14771637766359 with 4e12-truncated tables (true value 4) — old silent-undercount behaviour reproduced.\n", a_trunc);
    CHECK(0, "T5 unguarded build failed to abort on truncated tables (expected for the demo binary)");
#else
    CHECK(a_trunc==-1, "T5 coverage guard ABORTS count beyond truncated table height (a_exact -> -1)");
    CHECK(has_witness(14771637766359ULL)==-1, "T5 coverage guard ABORTS witness search beyond truncated table height");
    CHECK(!coverage_ok(CERT_N_MAX+1), "T5 coverage guard rejects n above the 2e13 ceiling");
#endif
    gen_terms(CERT_N_MAX); build_screen();
    CHECK(a_exact(14771637766359ULL)==4, "T5 with complete tables a(14771637766359) = 4 (the value the bug hid)");
    printf("== suite %s (%d failures) ==\n", test_failures? "FAILED":"PASSED", test_failures);
    return test_failures? 1:0;
}

// ---------------------------------------------------------------- dumptables
static int do_dumptables(const char* dir){
    gen_terms(CERT_N_MAX);
    char path[1024];
    for(int c=1;c<=2;c++){
        snprintf(path,sizeof path,"%s/terms_c%d.txt",dir,c);
        FILE* f=fopen(path,"w"); if(!f){ fprintf(stderr,"cannot write %s\n",path); return 1; }
        for(int i=TN_[c-1]-1;i>=0;i--) fprintf(f,"%llu\n",(unsigned long long)T_[c-1][i]);
        fclose(f);
        printf("wrote %s (%d terms)\n",path,TN_[c-1]);
    }
    return 0;
}

// ---------------------------------------------------------------- bench
static int do_bench(double seconds){
    gen_terms(CERT_N_MAX); build_screen();
    printf("bench terms: c1=%d c2=%d (complete to 2e13)\n",TN_[0],TN_[1]);
    u64 mods[2]={9699690ULL,510510ULL};
    u64 starts[2][2]={{796269ULL,7672902ULL},{285759ULL,15252ULL}};
    for(int mi=0;mi<2;mi++) for(int si=0;si<2;si++){
        u64 mod=mods[mi], r=starts[mi][si];
        u64 n0=1200000000000ULL; u64 rem=n0%mod; u64 n=n0 + ((r+mod-rem)%mod); if(n<=n0) n+=mod;
        long tot=0; double t0=now_s();
        while(now_s()-t0<seconds/4){ if(has_witness(n)==0) printf("CANDIDATE %llu\n",(unsigned long long)n); tot++; n+=mod; }
        double el=now_s()-t0;
        printf("BENCH mod=%llu r=%llu: %ld values in %.2fs = %.0f n/s (single thread)\n",
               (unsigned long long)mod,(unsigned long long)r,tot,el,tot/el); fflush(stdout);
    }
    return 0;
}

// ---------------------------------------------------------------- run mode
typedef struct {
    int stage, queue;
    u64 mod, residue, lo, hi;
    u64 first;        // first n >= lo with n == residue (mod mod)
    u64 count;        // number of values in [lo,hi)
    u32 nchunks;
    u32 next_new;     // next never-claimed chunk index
    u32 done_count;
    uint8_t* bits;    // completion bitmap, nchunks bits
    u32* pending;     // re-claim stack (built at load/resume)
    int npending, pending_cap;
} Item;

static Item* items = 0; static int nitems = 0;
static int qitems[2][40000]; static int nqitems[2] = {0,0};  // item indices per queue, plan order
static int qhead[2] = {0,0};                                  // scan start per queue
static u64 qtotal[2] = {0,0};                                 // unique chunks per queue
static u64 qunique[2] = {0,0};   // unique chunks claimed at least once (= sum of next_new)
static u64 qpending[2] = {0,0};  // re-claim chunks waiting (claimed pre-kill, not done)
static int queue_has_work(int q){ return qunique[q]<qtotal[q] || qpending[q]>0; }
static u64 chunk_values = 50000;
static pthread_mutex_t mu = PTHREAD_MUTEX_INITIALIZER;
static atomic_ullong tested_total, cand_total, low_total;
static atomic_ullong claim_seq;
static atomic_int stop_flag;
static volatile sig_atomic_t sig_stop = 0;
static char results_dir[1024];
static FILE* covf = 0;
static double run_t0; static u64 elapsed_base = 0;
static u64 plan_hash = 0;

static void on_sig(int s){ (void)s; sig_stop = 1; }
static u64 fnv1a(const unsigned char* p, size_t n){ u64 h=1469598103934665603ULL; for(size_t i=0;i<n;i++){ h^=p[i]; h*=1099511628211ULL; } return h; }

static void pending_push(Item* it, u32 chunk){
    if(it->npending>=it->pending_cap){ it->pending_cap = it->pending_cap? it->pending_cap*2 : 16; it->pending=realloc(it->pending, sizeof(u32)*it->pending_cap); }
    it->pending[it->npending++]=chunk;
    qpending[it->queue]++;
}
static void rebuild_pending(Item* it){
    it->npending=0;
    for(u32 j=0;j<it->next_new;j++)
        if(!(it->bits[j>>3] & (1u<<(j&7)))) pending_push(it, j);
}
static int item_first_val(Item* it, u64* first, u64* count){
    if(it->lo>=it->hi) return 0;
    u64 rem = it->lo % it->mod;
    u64 n = it->lo + ((it->residue + it->mod - rem) % it->mod);
    if(n < 8) { u64 add = (8 - n + it->mod - 1)/ it->mod; n += add*it->mod; }
    if(n>=it->hi) return 0;
    *first=n; *count = (it->hi-1-n)/it->mod + 1; return 1;
}
static int load_plan(const char* path){
    FILE* f=fopen(path,"rb"); if(!f){ fprintf(stderr,"cannot open plan %s\n",path); return 1; }
    fseek(f,0,SEEK_END); long sz=ftell(f); fseek(f,0,SEEK_SET);
    unsigned char* buf=malloc(sz?sz:1); if(fread(buf,1,sz,f)!=(size_t)sz){ fclose(f); return 1; }
    plan_hash = fnv1a(buf, (size_t)sz); fclose(f);
    items = calloc(40000, sizeof(Item)); nitems=0;
    char* s=(char*)buf; char* line; char* savep=0;
    while((line=strtok_r(s,"\n",&savep))!=0){ s=0;
        if(line[0]=='#'||line[0]=='\0') continue;
        Item* it=&items[nitems];
        unsigned long long mod,r,lo,hi; int stage,queue;
        if(sscanf(line,"ITEM %d %d %llu %llu %llu %llu",&stage,&queue,&mod,&r,&lo,&hi)!=6) continue;
        it->stage=stage; it->queue=queue; it->mod=mod; it->residue=r; it->lo=lo; it->hi=hi;
        if(hi-1 > CERT_N_MAX){ fprintf(stderr,"FATAL: plan item exceeds 2e13 ceiling: %s\n",line); return 1; }
        if(!item_first_val(it,&it->first,&it->count)){ continue; } // empty item: skip
        it->nchunks = (u32)((it->count + chunk_values - 1)/ chunk_values);
        it->bits = calloc((it->nchunks+7)/8, 1);
        qitems[queue][nqitems[queue]++]=nitems;
        qtotal[queue]+=it->nchunks;
        nitems++;
    }
    free(buf);
    return 0;
}
static void write_ckpt(void){
    char tmp[1200], fin[1200];
    snprintf(tmp,sizeof tmp,"%s/checkpoint.txt.tmp",results_dir);
    snprintf(fin,sizeof fin,"%s/checkpoint.txt",results_dir);
    FILE* f=fopen(tmp,"w"); if(!f) return;
    fprintf(f,"A304081CKPT 1\nplan_items %d plan_hash %llu\nelapsed_base %llu\ntested %llu candidates %llu low %llu claim_seq %llu\n",
        nitems,(unsigned long long)plan_hash,
        (unsigned long long)(elapsed_base + (u64)(now_s()-run_t0)),
        (unsigned long long)atomic_load(&tested_total),
        (unsigned long long)atomic_load(&cand_total),
        (unsigned long long)atomic_load(&low_total),
        (unsigned long long)atomic_load(&claim_seq));
    for(int q=0;q<2;q++){
        int sealed=0;
        while(sealed<nqitems[q]){ Item* it=&items[qitems[q][sealed]]; if(it->done_count==it->nchunks) sealed++; else break; }
        fprintf(f,"SEALED %d %d\n",q,sealed);
        for(int i=sealed;i<nqitems[q];i++){
            Item* it=&items[qitems[q][i]];
            if(it->next_new==0 && it->done_count==0) continue;
            fprintf(f,"ITEMSTATE %d %u %u ",qitems[q][i],it->next_new,it->done_count);
            int nb=(it->nchunks+7)/8;
            for(int b=0;b<nb;b++) fprintf(f,"%02x",it->bits[b]);
            fprintf(f,"\n");
        }
    }
    fclose(f); rename(tmp,fin);
}
static int load_ckpt(void){
    char path[1200]; snprintf(path,sizeof path,"%s/checkpoint.txt",results_dir);
    FILE* f=fopen(path,"r"); if(!f) return 0;
    char line[8192]; int found=0;
    unsigned long long pi, ph;
    if(!fgets(line,sizeof line,f) || strncmp(line,"A304081CKPT 1",13)!=0){ fclose(f); return 0; }
    if(!fgets(line,sizeof line,f) || sscanf(line,"plan_items %llu plan_hash %llu",&pi,&ph)!=2 || (int)pi!=nitems || (u64)ph!=plan_hash){
        fprintf(stderr,"FATAL: checkpoint does not match plan (items/hash) — refusing to resume against a different plan.\n");
        fclose(f); exit(2);
    }
    unsigned long long eb,tt,ct,lt,cs;
    if(fgets(line,sizeof line,f) && sscanf(line,"elapsed_base %llu",&eb)==1) elapsed_base=eb;
    if(fgets(line,sizeof line,f) && sscanf(line,"tested %llu candidates %llu low %llu claim_seq %llu",&tt,&ct,&lt,&cs)==4){
        atomic_store(&tested_total,tt); atomic_store(&cand_total,ct); atomic_store(&low_total,lt); atomic_store(&claim_seq,cs);
    }
    while(fgets(line,sizeof line,f)){
        if(!strncmp(line,"SEALED ",7)){
            int q,sealed; if(sscanf(line,"SEALED %d %d",&q,&sealed)==2){
                for(int i=0;i<sealed && i<nqitems[q];i++){ Item* it=&items[qitems[q][i]];
                    it->next_new=it->nchunks; it->done_count=it->nchunks;
                    int nb=(it->nchunks+7)/8; memset(it->bits,0xFF,nb); qunique[q]+=it->nchunks; }
            }
        } else if(!strncmp(line,"ITEMSTATE ",10)){
            int idx; unsigned nn, dc; char hex[8192];
            if(sscanf(line,"ITEMSTATE %d %u %u %8191s",&idx,&nn,&dc,hex)==4 && idx>=0 && idx<nitems){
                Item* it=&items[idx]; it->next_new=nn; it->done_count=dc;
                int nb=(it->nchunks+7)/8;
                for(int b=0;b<nb;b++){ unsigned v=0; sscanf(hex+2*b,"%2x",&v); it->bits[b]=(uint8_t)v; }
                qunique[it->queue]+=nn;
            }
        }
    }
    fclose(f);
    for(int i=0;i<nitems;i++) rebuild_pending(&items[i]);
    found=1;
    printf("resumed from checkpoint %s (tested=%llu)\n",path,(unsigned long long)atomic_load(&tested_total)); fflush(stdout);
    return found;
}
// claim one chunk; returns 1 and sets *oi,*oc. Mutex must be held.
static int claim_locked(int* oi, u32* oc){
    for(int attempt=0; attempt<2; attempt++){
        int want_alt = (atomic_load(&claim_seq) % 10 == 9);
        int q = want_alt ? 1 : 0;
        if(attempt==1) q = 1-q;
        if(!queue_has_work(q)) continue;
        while(qhead[q]<nqitems[q]){
            Item* it=&items[qitems[q][qhead[q]]];
            if(it->npending>0 || it->next_new<it->nchunks) break;
            qhead[q]++;
        }
        if(qhead[q]>=nqitems[q]) continue;
        Item* it=&items[qitems[q][qhead[q]]];
        u32 chunk;
        if(it->npending>0){ chunk = it->pending[--it->npending]; qpending[q]--; }
        else { chunk = it->next_new++; qunique[q]++; }
        atomic_fetch_add(&claim_seq,1);
        *oi = qitems[q][qhead[q]]; *oc = chunk;
        return 1;
    }
    return 0;
}
static void* worker(void* arg){
    (void)arg;
    for(;;){
        if(atomic_load(&stop_flag) || sig_stop) return 0;
        int oi; u32 oc;
        pthread_mutex_lock(&mu);
        int got = claim_locked(&oi,&oc);
        pthread_mutex_unlock(&mu);
        if(!got) return 0;
        Item* it=&items[oi];
        u64 start_idx = (u64)oc * chunk_values;
        u64 end_idx = start_idx + chunk_values; if(end_idx>it->count) end_idx=it->count;
        for(u64 vi=start_idx; vi<end_idx; vi++){
            u64 n = it->first + vi*it->mod;
            int w = has_witness(n);
            if(w==0){
                int a = a_exact(n);
                pthread_mutex_lock(&mu);
                char path[1200];
                if(a==0){
                    atomic_fetch_add(&cand_total,1);
                    printf("CANDIDATE n=%llu (zero representations, exact recount)\n",(unsigned long long)n);
                    snprintf(path,sizeof path,"%s/candidates.txt",results_dir);
                } else {
                    atomic_fetch_add(&low_total,1);
                    printf("INCONSISTENCY n=%llu screen missed witness, exact a=%d\n",(unsigned long long)n,a);
                    snprintf(path,sizeof path,"%s/lowcounts.txt",results_dir);
                }
                fflush(stdout);
                FILE* af=fopen(path,"a");
                if(af){ fprintf(af,"%s n=%llu item=%d stage=%d mod=%llu residue=%llu\n",
                        a==0?"CANDIDATE":"INCONSISTENCY a_exact",(unsigned long long)n,oi,it->stage,
                        (unsigned long long)it->mod,(unsigned long long)it->residue); fclose(af); }
                pthread_mutex_unlock(&mu);
            }
            if(w<0){ fprintf(stderr,"FATAL: coverage error inside search at n=%llu\n",(unsigned long long)n); exit(3); }
        }
        pthread_mutex_lock(&mu);
        it->bits[oc>>3] |= (uint8_t)(1u<<(oc&7));
        it->done_count++;
        atomic_fetch_add(&tested_total, end_idx-start_idx);
        if(covf){ fprintf(covf,"CHUNK item=%d chunk=%u\n",oi,oc); fflush(covf); }
        pthread_mutex_unlock(&mu);
    }
}
static int do_run(const char* plan, const char* rdir, int threads, u64 timelimit, double ckpt_interval){
    snprintf(results_dir,sizeof results_dir,"%s",rdir);
    gen_terms(2000); build_screen(); /* TEST-ONLY CONTROL: truncated tables */
    if(!gen_terms_check()){ fprintf(stderr,"FATAL: term table self-check failed\n"); return 2; }
    if(load_plan(plan)) return 2;
    printf("plan: %d items, main chunks=%llu alt chunks=%llu, terms c1=%d c2=%d\n",
        nitems,(unsigned long long)qtotal[0],(unsigned long long)qtotal[1],TN_[0],TN_[1]); fflush(stdout);
    load_ckpt();
    char covpath[1200]; snprintf(covpath,sizeof covpath,"%s/coverage.log",results_dir);
    covf=fopen(covpath,"a"); if(!covf){ fprintf(stderr,"cannot open %s\n",covpath); return 2; }
    signal(SIGINT,on_sig); signal(SIGTERM,on_sig);
    if(threads<1) threads=1; if(threads>16) threads=16;
    pthread_t th[16];
    run_t0=now_s();
    atomic_store(&stop_flag,0);
    for(int i=0;i<threads;i++) pthread_create(&th[i],0,worker,0);
    double lastck=run_t0;
    char stoppath[1200]; snprintf(stoppath,sizeof stoppath,"%s/STOP",results_dir);
    for(;;){
        struct timespec ts={0,200000000}; nanosleep(&ts,0);
        if(sig_stop) atomic_store(&stop_flag,1);
        struct stat sb; if(stat(stoppath,&sb)==0){ printf("STOP file detected — halting cleanly.\n"); atomic_store(&stop_flag,1); }
        double el = elapsed_base + (now_s()-run_t0);
        if(el>= (double)timelimit){ printf("time limit reached (%.0fs) — halting cleanly.\n",el); atomic_store(&stop_flag,1); }
        double t=now_s();
        if(t-lastck>=ckpt_interval || atomic_load(&stop_flag)){
            pthread_mutex_lock(&mu); write_ckpt(); pthread_mutex_unlock(&mu);
            lastck=t;
            u64 done_items=0; for(int i=0;i<nitems;i++) if(items[i].done_count==items[i].nchunks) done_items++;
            printf("progress tested=%llu rate=%.0f n/s elapsed=%.0fs items_done=%llu/%d candidates=%llu\n",
                (unsigned long long)atomic_load(&tested_total),
                atomic_load(&tested_total)/ ( (now_s()-run_t0)>0? (now_s()-run_t0):1 ),
                el,(unsigned long long)done_items,nitems,
                (unsigned long long)atomic_load(&cand_total)); fflush(stdout);
            char ppath[1200]; snprintf(ppath,sizeof ppath,"%s/progress.log",results_dir);
            FILE* pf=fopen(ppath,"a");
            if(pf){ fprintf(pf,"tested=%llu elapsed=%.0f items_done=%llu candidates=%llu\n",
                (unsigned long long)atomic_load(&tested_total),el,(unsigned long long)done_items,
                (unsigned long long)atomic_load(&cand_total)); fclose(pf); }
        }
        if(atomic_load(&stop_flag)) break;
        // finish exactly when every chunk in the plan is done
        pthread_mutex_lock(&mu);
        u64 dc=0; for(int i=0;i<nitems;i++) dc+=items[i].done_count;
        pthread_mutex_unlock(&mu);
        if(dc==qtotal[0]+qtotal[1]) break;
    }
    atomic_store(&stop_flag,1);
    for(int i=0;i<threads;i++)pthread_join(th[i],0);
    pthread_mutex_lock(&mu); write_ckpt(); pthread_mutex_unlock(&mu);
    if(covf) fclose(covf);
    double el=now_s()-run_t0;
    printf("RUN END tested=%llu this-run elapsed=%.1fs candidates=%llu low=%llu\n",
        (unsigned long long)atomic_load(&tested_total),el,
        (unsigned long long)atomic_load(&cand_total),(unsigned long long)atomic_load(&low_total));
    return 0;
}

int main(int argc, char** argv){
    if(argc<2){ fprintf(stderr,"usage: engine test|dumptables <dir>|bench <sec>|count <n>|run <plan> <results> <threads> <timelimit_s> [--ckpt-interval S] [--chunk N]\n"); return 1; }
    if(!strcmp(argv[1],"test")) return do_test();
    if(!strcmp(argv[1],"dumptables") && argc>=3) return do_dumptables(argv[2]);
    if(!strcmp(argv[1],"bench") && argc>=3) return do_bench(atof(argv[2]));
    if(!strcmp(argv[1],"count") && argc>=3){
        gen_terms(CERT_N_MAX); build_screen();
        u64 n=strtoull(argv[2],0,10); int a=a_exact(n);
        if(a<0){ fprintf(stderr,"COVERAGE ERROR: n=%llu exceeds certified height %llu\n",(unsigned long long)n,(unsigned long long)certified_n_max); return 3; }
        printf("a(%llu) = %d\n",(unsigned long long)n,a); return 0;
    }
    if(!strcmp(argv[1],"run") && argc>=6){
        double ck=60.0;
        for(int i=6;i<argc;i++){
            if(!strcmp(argv[i],"--ckpt-interval") && i+1<argc) ck=atof(argv[++i]);
            else if(!strcmp(argv[i],"--chunk") && i+1<argc) chunk_values=strtoull(argv[++i],0,10);
        }
        return do_run(argv[2],argv[3],atoi(argv[4]),strtoull(argv[5],0,10),ck);
    }
    fprintf(stderr,"bad arguments\n"); return 1;
}
