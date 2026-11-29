// Single-candidate EXACT verification for Erdős 396 k=17 witness claims.
// Usage: verify1 <n> [k]  -> runs the exact Kummer checker (check()) once, verbose.
#define main MAIN2
#include "search.cpp"
#undef main
int main(int argc, char** argv){
  const int LIM = 1000000;
  vector<bool> comp(LIM+1); vector<u64> primes;
  for(int i=2;i<=LIM;i++){ if(!comp[i]){ primes.push_back(i); if((long long)i*i<=LIM) for(long long j=1LL*i*i;j<=LIM;j+=i) comp[j]=true; } }
  u64 n = stoull(argv[1]);
  int k = argc>2 ? atoi(argv[2]) : 17;
  u64 bad = check(n, k, primes, true);
  printf("EXACT CHECK n=%llu k=%d -> %s\n", (unsigned long long)n, k, bad? "FAIL":"PASS");
  return bad? 1:0;
}
