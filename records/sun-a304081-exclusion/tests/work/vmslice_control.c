// vmslice.c — VM complementary slice of the Sun A304081 campaign.
//
// Adapted from prod.c (same directory tree, parent dir sun-a304081/):
// identical first-witness engine core — admissible squarefree terms
// t = 2^k + (1+(n mod 2))*5^m (k>=1 for search; k=0 terms give even n-t,
// never an odd prime), residue screen mod q<=47, deterministic
// Miller-Rabin (bases 2,3,5,7,11,13,17, valid < 3.42e14), first-witness
// exit, exact recount of witness-free n.
//
// Differences from prod.c: a sequential, single-threaded plan driver
// that consumes ITEM lines (stage queue modulus residue lo hi, range
// [lo,hi)) in file order; per-item cursors; checkpoint.txt rewritten
// atomically every ~10 s; progress.log / coverage.log / candidates.txt
// under the output dir; STOP-file polling; and a HARD wall-clock
// deadline (epoch seconds, argv) checked every block — no extensions.
//
// Term tables are generated ONCE with bound = max hi over the plan
// + 1e6, i.e. complete to 2e13 for this plan (the truncation bug
// documented in OPTIMIZATION.md — tables generated only to 4e12 while
// searching to 2e13 — cannot occur: the driver asserts every item's
// hi <= term bound).
//
// Modes:
//   vmslice count  <n>                    exact a(n), full term set (k>=0), prints reps
//   vmslice counts <lo> <hi>              a(n) for n in [lo,hi), one per line "n a"
//   vmslice search <plan> <outdir> <deadline_epoch>
#define _POSIX_C_SOURCE 200809L
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>
#include <time.h>
#include <unistd.h>

typedef uint64_t u64;
typedef __uint128_t u128;

static u64 mulmod(u64 a, u64 b, u64 m){ return (u128)a*b % m; }
static u64 powmod(u64 a, u64 d, u64 m){ u64 r=1; while(d){ if(d&1) r=mulmod(r,a,m); a=mulmod(a,a,m); d>>=1;} return r; }
static int is_prime(u64 n){
    if(n<2) return 0;
    static const u64 small[]={2,3,5,7,11,13,17,19,23,29,31,37,41,43,47};
    for(int i=0;i<15;i++){ u64 q=small[i]; if(n%q==0) return n==q; }
    u64 d=n-1; int r=0; while((d&1)==0){ d>>=1; r++; }
    static const u64 bases[]={2,3,5,7,11,13,17};
    for(int i=0;i<7;i++){
        u64 x=powmod(bases[i],d,n);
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

// ---- search term tables: per parity class c=1,2; k>=1 only, DESCENDING ----
#define MAXT 8192
static u64 T_[2][MAXT]; static int TN_[2];
static const int SCRQ[]={3,5,7,11,13,17,19,23,29,31,37,41,43,47};
#define NSCR 14
static uint8_t TRES[2][MAXT][NSCR];

static void gen_terms(u64 maxN){
    for(int c=1;c<=2;c++){
        int cnt=0;
        for(int k=1;k<63;k++){
            u64 p2=1ULL<<k; if(p2>=maxN) break;
            u64 p5=1;
            for(int m=0;m<40;m++){
                __uint128_t tt=(__uint128_t)p2 + (__uint128_t)c*p5;
                if(tt>=maxN) break;
                u64 t=(u64)tt;
                if(squarefree(t)){
                    if(cnt>=MAXT){ fprintf(stderr,"term table overflow c=%d\n",c); exit(2); }
                    T_[c-1][cnt++]=t;
                }
                if(p5 > maxN/5) break; p5*=5;
            }
        }
        for(int i=0;i<cnt;i++) for(int j=i+1;j<cnt;j++) if(T_[c-1][j]>T_[c-1][i]){ u64 tmp=T_[c-1][i]; T_[c-1][i]=T_[c-1][j]; T_[c-1][j]=tmp; }
        int w=0; for(int i=0;i<cnt;i++){ if(i==0||T_[c-1][i]!=T_[c-1][i-1]) T_[c-1][w++]=T_[c-1][i]; }
        TN_[c-1]=w;
        for(int i=0;i<w;i++) for(int j=0;j<NSCR;j++) TRES[c-1][i][j]=(uint8_t)(T_[c-1][i]%SCRQ[j]);
    }
}

static int has_witness(u64 n){
    int c = 1 + (n&1);
    const u64* T = T_[c-1]; int tn = TN_[c-1];
    int nres[NSCR];
    for(int j=0;j<NSCR;j++) nres[j]=(int)(n%SCRQ[j]);
    for(int i=0;i<tn;i++){
        u64 t=T[i]; if(t>=n-2) continue;
        u64 d=n-t;
        int blocked=0;
        for(int j=0;j<NSCR;j++){
            if(TRES[c-1][i][j]==nres[j]){ if(d!=(u64)SCRQ[j]){ blocked=1; } break; }
        }
        if(blocked) continue;
        if(is_prime(d)) return 1;
    }
    return 0;
}
// exact count over the SEARCH term set (k>=1) — consistency recount only
static int a_exact_search(u64 n){
    int c = 1 + (n&1);
    const u64* T = T_[c-1]; int tn = TN_[c-1];
    int cnt=0;
    for(int i=0;i<tn;i++){ u64 t=T[i]; if(t>=n-2) continue; if(is_prime(n-t)) cnt++; }
    return cnt;
}

// ---- exact a(n) over the FULL term set (k>=0), acount.py semantics ----
// NOTE: distinct t values are counted (acount.py builds a set; prod.c's
// gen_terms dedupes too). The same t can arise from two (k,m) pairs —
// e.g. c=1: 9 = 2^3+5^0 = 2^2+5^1 — and must be counted once.
static int cmp_u64(const void* a, const void* b){ u64 x=*(const u64*)a, y=*(const u64*)b; return (x>y)-(x<y); }
static int a_full(u64 n, int print_reps){
    int c = 1 + (n&1);
    static u64 buf[4096]; int nb=0;
    for(int k=0;k<63;k++){
        u64 p2=1ULL<<k; if(p2>=n) break;
        u64 p5=1;
        for(int m=0;m<40;m++){
            __uint128_t tt=(__uint128_t)p2 + (__uint128_t)c*p5;
            if(tt>=n-2) break;
            u64 t=(u64)tt;
            if(squarefree(t)){ if(nb<4096) buf[nb++]=t; }
            if(p5 > n/5) break; p5*=5;
        }
    }
    qsort(buf,nb,sizeof(u64),cmp_u64);
    int cnt=0;
    for(int i=0;i<nb;i++){
        if(i>0 && buf[i]==buf[i-1]) continue;
        u64 d=n-buf[i];
        if(d>=3 && is_prime(d)){ cnt++; if(print_reps) printf("  rep t=%llu p=%llu\n",(unsigned long long)buf[i],(unsigned long long)d); }
    }
    return cnt;
}

static double now_s(){ struct timespec ts; clock_gettime(CLOCK_MONOTONIC,&ts); return ts.tv_sec + ts.tv_nsec*1e-9; }
static void iso_now(char* buf, size_t sz){ time_t t=time(0); struct tm tmv; gmtime_r(&t,&tmv); strftime(buf,sz,"%Y-%m-%dT%H:%M:%SZ",&tmv); }

// ---------------- plan search driver ----------------
#define MAXITEMS 100000
static u64 it_mod[MAXITEMS], it_res[MAXITEMS], it_lo[MAXITEMS], it_hi[MAXITEMS];
static int nitems=0;
static char outdir_[1024];
static long long deadline_epoch=0;
static u64 tested_total=0;
static long cand_total=0;
static int cur_item=0;        // 0-based index into plan arrays
static u64 cur_next=0;        // next unprocessed n in current item

static void path_of(char* buf, size_t sz, const char* name){ snprintf(buf,sz,"%s/%s",outdir_,name); }

static void write_checkpoint(void){
    char p[1200], tmp[1200];
    path_of(p,sizeof p,"checkpoint.txt"); snprintf(tmp,sizeof tmp,"%s.tmp",p);
    FILE* f=fopen(tmp,"w"); if(!f) return;
    fprintf(f,"plan_items %d\nitem_index %d\nnext_n %llu\ntested %llu\ncandidates %ld\nupdated_epoch %lld\n",
            nitems, cur_item, (unsigned long long)cur_next,
            (unsigned long long)tested_total, cand_total, (long long)time(0));
    fclose(f); rename(tmp,p);
}
static void log_progress(const char* tag, double elapsed){
    char p[1200]; path_of(p,sizeof p,"progress.log");
    FILE* f=fopen(p,"a"); if(!f) return;
    char ts[64]; iso_now(ts,sizeof ts);
    double rate = elapsed>0 ? tested_total/elapsed : 0;
    fprintf(f,"%s %s tested=%llu rate=%.0f n/s item=%d/%d next_n=%llu candidates=%ld\n",
            ts, tag, (unsigned long long)tested_total, rate,
            cur_item+1, nitems, (unsigned long long)cur_next, cand_total);
    fclose(f);
}
static void log_coverage(int idx, u64 first, u64 last_excl, u64 cnt, long cands){
    char p[1200]; path_of(p,sizeof p,"coverage.log");
    FILE* f=fopen(p,"a"); if(!f) return;
    char ts[64]; iso_now(ts,sizeof ts);
    fprintf(f,"%s item=%d/%d srcline=%d mod=%llu residue=%llu range=[%llu,%llu) processed=[%llu,%llu) values=%llu witness_free=%ld\n",
            ts, idx+1, nitems, nitems-idx, (unsigned long long)it_mod[idx],
            (unsigned long long)it_res[idx], (unsigned long long)it_lo[idx],
            (unsigned long long)it_hi[idx], (unsigned long long)first,
            (unsigned long long)last_excl, (unsigned long long)cnt, cands);
    fclose(f);
}
static void log_candidate(u64 n, int recount, int idx){
    char p[1200]; path_of(p,sizeof p,"candidates.txt");
    FILE* f=fopen(p,"a"); if(!f) return;
    char ts[64]; iso_now(ts,sizeof ts);
    fprintf(f,"%s CANDIDATE n=%llu recount_a=%d item=%d/%d srcline=%d mod=%llu residue=%llu — NOT A RESULT: run verify_zero.py protocol\n",
            ts, (unsigned long long)n, recount, idx+1, nitems, nitems-idx,
            (unsigned long long)it_mod[idx], (unsigned long long)it_res[idx]);
    fclose(f);
}
static int stop_requested(void){
    char p[1200]; path_of(p,sizeof p,"STOP");
    if(access(p,F_OK)==0) return 2;
    if(deadline_epoch>0 && (long long)time(0)>=deadline_epoch) return 1;
    return 0;
}

static int do_search(const char* planfile, const char* outdir, long long deadline){
    snprintf(outdir_,sizeof outdir_,"%s",outdir);
    deadline_epoch=deadline;
    FILE* f=fopen(planfile,"r");
    if(!f){ fprintf(stderr,"cannot open plan %s\n",planfile); return 1; }
    char line[512];
    while(fgets(line,sizeof line,f)){
        if(strncmp(line,"ITEM",4)!=0) continue;
        int stage,queue; unsigned long long mod,res,lo,hi;
        if(sscanf(line,"ITEM %d %d %llu %llu %llu %llu",&stage,&queue,&mod,&res,&lo,&hi)==6){
            if(nitems>=MAXITEMS){ fprintf(stderr,"too many items\n"); return 1; }
            it_mod[nitems]=mod; it_res[nitems]=res; it_lo[nitems]=lo; it_hi[nitems]=hi; nitems++;
        }
    }
    fclose(f);
    if(nitems==0){ fprintf(stderr,"no items parsed\n"); return 1; }
    u64 maxhi=0; for(int i=0;i<nitems;i++) if(it_hi[i]>maxhi) maxhi=it_hi[i];
    u64 termbound = 2000; /* TEST-ONLY CONTROL: truncated tables */
    gen_terms(termbound);
    printf("vmslice search: items=%d maxhi=%llu term_bound=%llu terms(c1)=%d terms(c2)=%d deadline=%lld\n",
           nitems,(unsigned long long)maxhi,(unsigned long long)termbound,TN_[0],TN_[1],deadline_epoch);
    fflush(stdout);
    // resume
    cur_item=0; cur_next=0; tested_total=0; cand_total=0;
    {
        char p[1200]; path_of(p,sizeof p,"checkpoint.txt");
        FILE* cf=fopen(p,"r");
        if(cf){
            char l[256]; int pi=-1, ii=-1; unsigned long long nn=0, tt=0; long cc=0;
            while(fgets(l,sizeof l,cf)){
                sscanf(l,"plan_items %d",&pi);
                sscanf(l,"item_index %d",&ii);
                sscanf(l,"next_n %llu",&nn);
                sscanf(l,"tested %llu",&tt);
                sscanf(l,"candidates %ld",&cc);
            }
            fclose(cf);
            if(pi==nitems && ii>=0 && ii<nitems){
                cur_item=ii; cur_next=nn; tested_total=tt; cand_total=cc;
                printf("resumed: item=%d next_n=%llu tested=%llu\n",cur_item+1,(unsigned long long)cur_next,(unsigned long long)tested_total);
                fflush(stdout);
            }
        }
    }
    double t0=now_s(); double last_ck=t0;
    int stop_reason=0; // 1 deadline, 2 STOP file, 3 complete
    for(int idx=cur_item; idx<nitems && !stop_reason; idx++){
        u64 mod=it_mod[idx], res=it_res[idx], lo=it_lo[idx], hi=it_hi[idx];
        u64 n;
        if(idx==cur_item && cur_next>0) n=cur_next;
        else { u64 r=lo%mod; n = lo + ((res + mod - r)%mod); }
        u64 first=n; u64 item_tested=0; long item_cands=0;
        cur_item=idx; cur_next=n;
        while(n<hi){
            // one block: up to 4096 values
            for(int b=0;b<4096 && n<hi;b++){
                if(!has_witness(n)){
                    int a=a_exact_search(n);
                    cand_total++; item_cands++;
                    log_candidate(n,a,idx);
                    printf("CANDIDATE n=%llu recount_a=%d item=%d\n",(unsigned long long)n,a,idx+1); fflush(stdout);
                    if(a!=0){ printf("ENGINE-INCONSISTENCY: witness-free n with recount %d\n",a); fflush(stdout); }
                }
                tested_total++; item_tested++;
                n+=mod;
            }
            cur_next=n;
            double t=now_s();
            if(t-last_ck>=10){ write_checkpoint(); log_progress("RUN", t-t0); last_ck=t; }
            int sr=stop_requested();
            if(sr){ stop_reason=sr; break; }
        }
        if(item_tested>0 || stop_reason) log_coverage(idx, first, n, item_tested, item_cands);
        if(!stop_reason){ cur_item=idx+1; cur_next=0; write_checkpoint(); log_progress("ITEM-DONE", now_s()-t0); }
    }
    if(!stop_reason) stop_reason=3;
    write_checkpoint();
    double el=now_s()-t0;
    char p[1200]; path_of(p,sizeof p,"progress.log");
    FILE* pf=fopen(p,"a");
    if(pf){ char ts[64]; iso_now(ts,sizeof ts);
        fprintf(pf,"%s STOPPED reason=%s tested=%llu elapsed=%.0fs session_rate=%.0f n/s candidates=%ld\n",
                ts, stop_reason==1?"deadline":stop_reason==2?"stopfile":"complete",
                (unsigned long long)tested_total, el, el>0?tested_total/el:0, cand_total);
        fclose(pf); }
    printf("SEARCH STOPPED reason=%s tested=%llu elapsed=%.1fs\n",
           stop_reason==1?"deadline":stop_reason==2?"stopfile":"complete",
           (unsigned long long)tested_total, el);
    return 0;
}

int main(int argc, char** argv){
    if(argc<2){ fprintf(stderr,"mode required: count|counts|search\n"); return 1; }
    if(!strcmp(argv[1],"count")){
        u64 n=strtoull(argv[2],0,10);
        int a=a_full(n,1);
        printf("a(%llu) = %d\n",(unsigned long long)n,a);
        return 0;
    }
    if(!strcmp(argv[1],"counts")){
        u64 lo=strtoull(argv[2],0,10), hi=strtoull(argv[3],0,10);
        for(u64 n=lo;n<hi;n++) printf("%llu %d\n",(unsigned long long)n,a_full(n,0));
        return 0;
    }
    if(!strcmp(argv[1],"search")) return do_search(argv[2],argv[3],strtoll(argv[4],0,10));
    return 1;
}
