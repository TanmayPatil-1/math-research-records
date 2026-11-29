// Erdős 396, step R1.H2.R1.H2: find n with descFactorial n 18 | centralBinom n (k = 17).
// Exact check via Kummer: for every prime p, v_p(prod_{i=0}^{17} (n-i)) <= carries_p(n),
// where carries_p(n) = #{i>=1 : p^i <= 2*(n mod p^i)} = v_p(C(2n,n)).
#include <bits/stdc++.h>
using namespace std;
using u64 = uint64_t; using u128 = __uint128_t;

u64 mulmod(u64 a, u64 b, u64 m){ return (u128)a*b%m; }
u64 powmod(u64 a, u64 d, u64 m){ u64 r=1; while(d){ if(d&1) r=mulmod(r,a,m); a=mulmod(a,a,m); d>>=1;} return r; }
bool isPrime(u64 n){
  if(n<2) return false;
  for(u64 p:{2,3,5,7,11,13,17,19,23,29,31,37}){ if(n%p==0) return n==p; }
  u64 d=n-1; int s=0; while((d&1)==0){d>>=1;s++;}
  for(u64 a:{2ULL,325ULL,9375ULL,28178ULL,450775ULL,9780504ULL,1795265022ULL}){
    if(a%n==0) continue; u64 x=powmod(a,d,n); if(x==1||x==n-1) continue;
    bool comp=true; for(int r=1;r<s;r++){ x=mulmod(x,x,n); if(x==n-1){comp=false;break;} }
    if(comp) return false;
  }
  return true;
}
mt19937_64 rng(0x396396ULL);
u64 pollard(u64 n){
  if(n%2ULL==0ULL) return 2;
  if(n%3ULL==0ULL) return 3;
  u64 c = uniform_int_distribution<u64>(1, n-1)(rng);
  u64 x = uniform_int_distribution<u64>(0, n-1)(rng);
  u64 y = x; u64 d = 1;
  auto f = [&](u64 v){ return (mulmod(v,v,n)+c)%n; };
  while(d==1){ x=f(x); y=f(f(y)); d = std::gcd<u64>(x>y?x-y:y-x, n); }
  if(d==n) return pollard(n);
  return d;
}
void factorRec(u64 n, map<u64,int>& out){
  if(n==1) return;
  if(isPrime(n)){ out[n]++; return; }
  u64 d = pollard(n); factorRec(d,out); factorRec(n/d,out);
}
// small trial division first; returns residual
u64 stripSmall(u64 n, const vector<u64>& primes, map<u64,int>& out, u64 lim){
  for(u64 p: primes){ if(p>lim || p*p>n) break; while(n%p==0){ out[p]++; n/=p; } }
  return n;
}
int carries(u64 p, u64 n){
  // count i>=1 with p^i <= 2*(n mod p^i); iterate while p^i <= 2n
  int c = 0; u128 pw = p; u128 two_n = (u128)2*n;
  while(pw <= two_n){
    u64 mod = (u64)((u128)n % pw);
    if(pw <= (u128)2*mod) c++;
    pw *= p;
  }
  return c;
}
// returns 0 = pass; else offending prime
u64 check(u64 n, int k, const vector<u64>& primes, bool verbose){
  map<u64,int> acc;
  for(int i=0;i<=k;i++){
    u64 m = n - (u64)i; map<u64,int> f;
    u64 r = stripSmall(m, primes, f, 1000000ULL);
    if(r>1){
      if(isPrime(r)) f[r]++;
      else factorRec(r, f);
    }
    for(auto& kv : f) acc[kv.first] += kv.second;
  }
  (void)0;
  for(auto& kv : acc){
    int c = carries(kv.first, n);
    if(kv.second > c){
      if(verbose) fprintf(stderr, "  fail at p=%llu: v_p(fact)=%d carries=%d\n",
        (unsigned long long)kv.first, kv.second, c);
      return kv.first;
    }
  }
  return 0;
}

// Fast candidate test: returns 0 pass, else offending prime (or 1 for fast-fail).
u64 checkFast(u64 n, int k, const vector<u64>& primes){
  map<u64,int> acc;
  u128 two_n = (u128)2*n;
  for(int i=0;i<=k;i++){
    u64 m = n - (u64)i; map<u64,int> f;
    u64 r = stripSmall(m, primes, f, 100000ULL);
    if(r>1){
      if(isPrime(r)){
        if((u128)r*r > two_n && r > 34) return r; // carries(r)=0 but r | falling factorial
        f[r]++;
      } else factorRec(r, f);
    }
    for(auto& kv : f){
      acc[kv.first] += kv.second;
      // early abort: valuation of a prime seen so far already exceeds its carry budget
      // is NOT valid mid-loop (later numbers only add), so it IS valid: valuations only grow.
      if(acc[kv.first] > carries(kv.first, n)) return kv.first;
    }
  }
  return 0;
}
int main(int argc, char** argv){
  // sieve primes to 1e6
  const int LIM = 1000000;
  vector<bool> comp(LIM+1); vector<u64> primes;
  for(int i=2;i<=LIM;i++){ if(!comp[i]){ primes.push_back(i); if((long long)i*i<=LIM) for(long long j=1LL*i*i;j<=LIM;j+=i) comp[j]=true; } }
  string mode = argc>1 ? argv[1] : "validate";
  if(mode=="validate"){
    struct Case{ u64 n; int k; bool expect; };
    vector<Case> cases = {
      {45153ULL, 4, true},
      {8178ULL, 3, true},
      {2480ULL, 2, true},
      {20021368432952099ULL, 16, true},
      {20021368432952099ULL, 17, false},
    };
    for(auto& cs : cases){
      u64 bad = check(cs.n, cs.k, primes, true);
      printf("n=%llu k=%d -> %s (expected %s)\n", (unsigned long long)cs.n, cs.k,
             bad? "FAIL":"PASS", cs.expect? "PASS":"FAIL");
    }
    return 0;
  }
  if(mode=="search"){
    u64 lo = stoull(argv[2]); u64 hi = stoull(argv[3]); int k = atoi(argv[4]);
    long long tested=0, fullpass=0;
    auto t0 = chrono::steady_clock::now();
    for(u64 n=lo; n<hi; n++){
      tested++;
      u64 bad = checkFast(n, k, primes);
      if(!bad){ printf("FOUND n=%llu k=%d\n", (unsigned long long)n, k); fflush(stdout); fullpass++; }
      if(tested % 200000 == 0){
        auto t1 = chrono::steady_clock::now();
        double el = chrono::duration<double>(t1-t0).count();
        fprintf(stderr, "tested=%lld at n=%llu rate=%.0f/s found=%lld\n", tested,
          (unsigned long long)n, tested/el, fullpass);
      }
    }
    printf("DONE tested=%lld found=%lld\n", tested, fullpass);
    return 0;
  }
  return 1;
}
