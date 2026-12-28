#pragma once
#ifdef NDEBUG
#error Assertions must be enabled
#endif
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <cstdint>

#include <fstream>
#include <iostream>
#include <numeric>
#include <random>
#include <sstream>
#include <string>
#include <vector>
using namespace std;
constexpr unsigned N = 1u<<14, B=N/64;
using U=uint64_t;
unsigned letter(unsigned x,int i){return (x>>(12-2*i))&3;}
string show(int x){string s;for(int i=0;i<7;i++)s+=char('0'+letter(x,i));return s;}
int word(const string& s){
    int x=0;assert(s.size()==7);
    for(char c:s){assert('0'<=c&&c<='3');x=(x<<2)+(c-'0');}return x;
}
int reverse7(int w){int a=0;for(int k=0;k<7;k++,w>>=2)a=a*4+(w&3);return a;}
int act(int x,const array<int,4>&p,bool rev){
    int u=0;for(int i=0;i<7;i++)u=u*4+p[letter(x,rev?6-i:i)];return u;
}
int distance_dp(unsigned a,unsigned b){
    int f[8]={0,1,2,3,4,5,6,7};
    for(int i=0;i<7;i++){
        int prev=f[0]++;
        for(int j=0;j<7;j++){
            int v=f[j+1];
            f[j+1]=min(min(v,f[j])+1,prev+int(letter(a,i)!=letter(b,j)));
            prev=v;
        }
    }
    return f[7];
}
int distance_myers(const array<unsigned,4>&eq,unsigned y){
    unsigned pos=~0u,neg=0;int z=7;
    for(int j=0;j<7;j++){
        unsigned a=eq[letter(y,j)],x=a|neg,h=(((a&pos)+pos)^pos)|a;
        unsigned inc=neg|~(h|pos),dec=h&pos;
        z+=int((inc>>6)&1)-int((dec>>6)&1);
        inc=(inc<<1)|1;dec<<=1;
        pos=dec|~(x|inc);
        neg=inc&x;
    }
    return z;
}
struct alignas(64) Bits{
    U d[B];
    void clear(){fill(d,d+B,0);}
    void fillall(){fill(d,d+B,~0ULL);}
    bool at(int x)const{return d[x/64]>>(x%64)&1;}
    void add(int x){d[x/64]|=U(1)<<(x%64);}
    void drop(int x){d[x/64]&=~(U(1)<<(x%64));}
    void meet(const Bits&a){for(int j=0;j<int(B);j++)d[j]&=a.d[j];}
    int size()const{int n=0;for(U a:d)n+=popcount(a);return n;}
    template<class Func>void each(Func f) const{
        for(int j=0;j<int(B);j++)for(U x=d[j];x;x&=x-1)f(64*j+countr_zero(x));
    }
};
alignas(64) Bits g[N];
int degreeN[N];
void graph(bool verify=false){
    int64_t cnt=0;
    // Prefix before symbol renaming changes the distance only if a symbol is not renamed globally.
    for(unsigned i=0;i<N;i++){
        array<unsigned,4> eq{};
        for(int k=0;k<7;k++)eq[letter(i,k)]|=1U<<k;
        for(int j=0;j<int(N);j+=64){
            U bits=0;
            for(int k=0;k<64;k++){
                int v=distance_myers(eq,j+k);
                if(verify && (i%337==0||(j+k)%991==0))assert(v==distance_dp(i,j+k));
                bits|=U(v>=5)<<k;
            }
            g[i].d[j/64]=bits;
        }
        degreeN[i]=g[i].size();cnt+=degreeN[i];
    }
    if(verify){
        for(int i=0;i<int(N);i++)for(int j=0;j<i;j++)assert(g[i].at(j)==g[j].at(i));
    }
    cerr<<"directed "<<cnt<<" degree "<<*min_element(degreeN,degreeN+N)<<".."<<*max_element(degreeN,degreeN+N)<<"\n";
}
bool correct(const vector<int>&v){
    for(int i=0;i<(int)v.size();i++)for(int j=0;j<i;j++)if(distance_dp(v[i],v[j])<5)return false;
    return true;
}
void display(vector<int> v){
    assert(correct(v));sort(v.begin(),v.end());cout<<v.size();for(int x:v)cout<<" "<<show(x);cout<<endl;
}
