// Compile with c++ -std=c++17 -O3 audit_polygon.cpp -o audit_polygon
// Then ./audit_polygon produces the CSV rows through n=9.
#include <algorithm>
#include <array>
#include <cassert>
#include <cmath>
#include <iostream>
#include <set>
#include <vector>
using M=unsigned;
using W=unsigned long long;
constexpr int MAX=10;
M unit(int k){return 1u<<k;}
int pop(M m){return __builtin_popcount(m);}
int first(M m){return __builtin_ctz(m);}
M low(int k){return unit(k)-1;}

struct Audit{
 int n,d=0;
 M index[MAX][MAX]{};
 std::vector<W> hit;
 std::vector<M> triang(int a,int b){
   if(a+1==b)return {0};
   std::vector<M> result;
   for(int x=a+1;x<b;x++){
     M root=index[a][x]|index[x][b];
     auto left=triang(a,x),right=triang(x,b);
     for(M u:left)for(M v:right)result.push_back(u|v|root);
   }
   return result;
 }
 bool yes(M graph){return hit[graph/64]>>(graph%64)&1;}
 void closure(const std::vector<M>& minimal){
   hit.assign((unit(d)+63)/64,0);
   for(M f:minimal)hit[f/64]|=W(1)<<(f%64);
   for(int k=0;k<d;k++){
     if(k<6){
       W mask=0;
       for(int i=0;i<64;i++)if(!(i&unit(k)))mask|=W(1)<<i;
       for(W& b:hit)b|=(b&mask)<<unit(k);
     }else{
       M stride=unit(k-6);
       for(M i=0;i<hit.size();i+=stride*2)
         for(M j=i;j<i+stride;j++)hit[j+stride]|=hit[j];
     }
   }
 }
 // Root at leaf zero. For every binary resolution of a subset of the
 // remaining leaves, store all the failed cyclic quartets as a bit mask.
 std::vector<M> failures(){
   std::array<std::vector<M>,1<<MAX> data;
   for(M s=2;s<unit(n);s+=2){
     if(pop(s)==1){data[s].push_back(0);continue;}
     M broken=0;
     for(int i=0;i<n;i++)if(bool(s&unit(i))!=bool(s&unit((i+1)%n)))
       for(int j=i+1;j<n;j++)if(bool(s&unit(j))!=bool(s&unit((j+1)%n)))broken|=index[i][j];
     for(M a=(s-1)&s;a;a=(a-1)&s)if(a<(s^a)){
        for(M u:data[a])for(M v:data[s^a])data[s].push_back(u|v|broken);
     }
   }
   return data[low(n)^1];
 }
 long long sat=0, smallest_count=0;
 int smallest=999,highest=0;
 void check_saturation(M graph){
   ++sat;
   int degree[MAX]{},edges=n+pop(graph);
   if(edges<smallest){smallest=edges;smallest_count=0;}
   if(edges==smallest)++smallest_count;
   highest=std::max(highest,edges);
   int b=0;
   for(int i=1;i<=n;i++)b+=31-__builtin_clz(i);
   assert(edges>=b);
   // Usability on each directed boundary arc, from short to long.
   bool usable[MAX][MAX]{};
   for(int i=0;i<n;i++)usable[i][(i+1)%n]=true;
   for(int delta=2;delta<n;delta++)for(int i=0;i<n;i++){
      int j=(i+delta)%n;
      bool split=false;
      for(int h=1;h<delta;h++){
         int k=(i+h)%n;
         split|=usable[i][k]&&usable[k][j];
      }
      bool edge=!index[i][j]||(graph&index[i][j]);
      usable[i][j]=edge&&split;
      if(!edge)assert(split);
   }
   for(int i=0;i<n;i++)for(int j=i+1;j<n;j++){
      assert(!usable[i][j]||!usable[j][i]);
      if(!index[i][j]||(graph&index[i][j])){++degree[i];++degree[j];}
   }
   for(int D=1;D<n;D++){
      int m=0;
      for(int i=0;i<n;i++)if(degree[i]<=D)++m;
      if(!m)continue;
      for(int i=0;i<n;i++)if(degree[i]<=D){
         int exceptional=0;
         for(int j=0;j<n;j++)if(i!=j&&degree[j]<=D){
           bool edge=!index[i][j]||(graph&index[i][j]);
           bool lo=false,hi=false;
           for(int k=0;k<n;k++)if(k!=i&&k!=j&&
             (!index[i][k]||(graph&index[i][k]))&&(!index[k][j]||(graph&index[k][j]))){
             if(degree[k]<=D)lo=true;
             if(degree[k]>D&&usable[i][k]&&usable[k][j]&&(k+n-i)%n<(j+n-i)%n)hi=true;
           }
           if(edge||lo)++exceptional;else assert(hi);
         }
         assert(exceptional<=D*D);
      }
   }
 }
 void run(int size){
   n=size;
   for(int i=0;i<n;i++)for(int j=i+2;j<n;j++)
      if(j-i+1<n)index[i][j]=index[j][i]=unit(d++);
   auto tri=triang(0,n-1);
   closure(tri);
   auto fail=failures();
   for(M mask:fail)assert(yes(mask));
   std::set<M> realized(fail.begin(),fail.end());
   for(M mask:tri){assert(pop(mask)==n-3);assert(realized.count(mask));}
   for(M f=0;f<unit(d);f++)if(!yes(f)){
      bool maximal=true;
      for(M bits=low(d)^f;bits;bits&=bits-1)if(!yes(f|(bits&-bits))){maximal=false;break;}
      if(maximal)check_saturation(f);
   }
   std::cout<<n<<","<<d<<","<<unit(d)<<","<<tri.size()<<","<<fail.size()<<","<<sat<<","<<smallest<<","<<smallest_count<<","<<highest<<","<<n*(n-1)/2-smallest<<std::endl;
 }
};
int main(){
 std::cout<<"n,diagonals,allowed_graphs,triangulations,binary_trees,saturated_graphs,min_edges,minimizers,max_edges,max_blocker"<<std::endl;
 for(int n=4;n<=9;n++)Audit{}.run(n);
}
