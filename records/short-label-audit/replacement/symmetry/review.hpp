// Independent graph built by dynamic programming on one canonical left
// argument per simultaneous alphabet renaming, then lifted to all pairs.
#pragma once
#ifdef NDEBUG
#error Keep assertions enabled
#endif
#include <algorithm>
#include <array>
#include <cassert>
#include <bit>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <set>
#include <string>
#include <vector>
using namespace std;
using Mask=uint64_t;
using Alphabet=array<int,4>;
constexpr int LIMIT=16384;
using Row=array<Mask,LIMIT/64>;
using Digits=array<int,7>;
static Row edge[LIMIT];
static vector<Alphabet> substitutions;
static Digits decompose(int u){
    Digits d{};
    for(int i=7;i-->0;u>>=2)d[i]=u&3;
    return d;
}
static string printword(int v){
    string s;
    for(int i:decompose(v))s.push_back(char(48+i));
    return s;
}
static int moved(int v,const Alphabet& p,bool rev){
    auto d=decompose(v);if(rev)reverse(d.begin(),d.end());
    int result=0;
    for(int i:d)result=4*result+p[i];
    return result;
}
static bool neighbor(int a,int b){return (edge[a][b>>6]>>(b&63))&1;}
static int cost(const Digits& x,const Digits& y){
    int f[8][8];
    for(int i=0;i<8;i++)f[i][0]=f[0][i]=i;
    for(int i=1;i<8;i++)for(int j=1;j<8;j++)
        f[i][j]=min({f[i-1][j]+1,f[i][j-1]+1,f[i-1][j-1]+int(x[i-1]!=y[j-1])});
    return f[7][7];
}
static void make_graph(){
    Alphabet p{0,1,2,3};
    do{substitutions.push_back(p);}while(next_permutation(p.begin(),p.end()));
    static uint16_t renamed[24][LIMIT];
    for(int h=0;h<24;h++)for(int x=0;x<LIMIT;x++)
        renamed[h][x]=moved(x,substitutions[h],false);
    int roots=0;uint64_t arcs=0;
    for(int x=0;x<LIMIT;x++){
        int h=0;
        for(int j=1;j<24;j++)if(renamed[j][x]<renamed[h][x])h=j;
        if(h==0){
            roots++;
            auto w=decompose(x);
            for(int y=0;y<LIMIT;y++)if(cost(w,decompose(y))>=5)
                edge[x][y/64]|=Mask(1)<<(y%64);
        }else{
            int a=renamed[h][x];
            assert(a<x);
            for(int y=0;y<LIMIT;y++)if(neighbor(a,renamed[h][y]))
                edge[x][y/64]|=Mask(1)<<(y%64);
        }
        for(Mask m:edge[x])arcs+=popcount(m);
    }
    assert(roots==715&&arcs==166266744);
    cout<<"DP row representatives "<<roots<<" graph size "<<arcs/2<<endl;
}
struct Tally{
    uint64_t visits=0;
    set<vector<int>> representatives;
    void report(vector<int> solution){
        assert(solution.size()>=20);
        for(int a:solution)for(int b:solution)if(a!=b)
            assert(cost(decompose(a),decompose(b))>=5);
        assert(set<int>(solution.begin(),solution.end()).size()==solution.size());
        if(solution.size()==20)for(int v=0;v<LIMIT;v++){
            if(all_of(solution.begin(),solution.end(),[&](int x){return neighbor(v,x);})){
                solution.push_back(v);break;
            }
        }
        vector<int> canonical;
        for(auto& p:substitutions)for(bool rev:{false,true}){
            vector<int> image;
            for(int w:solution)image.push_back(moved(w,p,rev));
            sort(image.begin(),image.end());
            if(canonical.empty()||image<canonical)canonical=move(image);
        }
        ++visits;
        if(representatives.insert(canonical).second){
            cout<<(solution.size()>20?"HIT ":"class ")<<solution.size();
            for(auto v:canonical)cout<<" "<<printword(v);
            cout<<endl;
        }
        assert(solution.size()==20);
    }
};
