#define main MAIN2
#include "search.cpp"
#undef main
int main(){
  const int LIM = 1000000;
  vector<bool> comp(LIM+1); vector<u64> primes;
  for(int i=2;i<=LIM;i++){ if(!comp[i]){ primes.push_back(i); if((long long)i*i<=LIM) for(long long j=1LL*i*i;j<=LIM;j+=i) comp[j]=true; } }
  mt19937_64 rr(12345);
  int agree=0, tot=0;
  for(int t=0;t<300;t++){
    u64 n = 10000000000000ULL + rr()%100000000ULL;
    bool a = check(n, 17, primes, false)==0;
    bool b = checkFast(n, 17, primes)==0;
    tot++; if(a==b) agree++; else printf("DISAGREE n=%llu check=%d fast=%d\n",(unsigned long long)n,a,b);
  }
  printf("agreement %d/%d\n", agree, tot);
  return 0;
}
