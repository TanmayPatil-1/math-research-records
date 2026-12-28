// Independent route. For each 8-subset of the example, accept exactly
// one completion to 20 even when the other 12 original words are allowed.
#include "../symmetry/graph.hpp"
#ifdef __BMI2__
#include <immintrin.h>
#endif
#include <set>
#include <tuple>
#include <stdexcept>
using Perm=array<int,20>;
int K=8,target=20;
U steps,checks,success,different_count,capacity,roots;
int maximum;
vector<int> reference_words;
Bits typed;
int answer[21];
U pack_selected(U x,U mask){
#ifdef __BMI2__
    return _pext_u64(x,mask);
#else
    U t=0,b=1;
    for(;mask;mask&=mask-1,b<<=1)if((mask&-mask)&x)t|=b;
    return t;
#endif
}
template<int W>struct Clique{
    struct Set{
        U d[W]{};
        int count()const{int n=0;for(U v:d)n+=popcount(v);return n;}
        bool enough(int m)const{
            for(int j=0;j<W;j++)if((m-=popcount(d[j]))<=0)return true;
            return false;
        }
        bool nonempty()const{U s=0;for(U v:d)s|=v;return s;}
        void disable(int x){d[x/64]&=~(U(1)<<(x%64));}
        Set meet(const Set& q)const{Set z;for(int j=0;j<W;j++)z.d[j]=d[j]&q.d[j];return z;}
        void subtract(const Set& q){for(int j=0;j<W;j++)d[j]&=~q.d[j];}
    };
    Set neighbors[64*W];
    int words[64*W],que[22][64*W];
    int found=0;
    void complete(){
        checks++;bool novel=false;
        for(int i=K;i<target;i++)novel|=!typed.at(answer[i]);
        if(novel){
            different_count++;
            vector<int> v(answer,answer+target);
            cout<<"different ";display(v);cout<<flush;
            throw runtime_error("a distinct completion was found");
        }
        success++;found++;
    }
    void recurse(Set available,int need){
        steps++;
        auto& stack=que[need];
        int n=0;
        Set rest=available;
        int idx=1;
        while(rest.nonempty()){
            if(idx<need && !rest.enough(need-idx+1))return;
            Set layer=rest;
            for(int i=0;i<W;i++)while(layer.d[i]){
                int x=64*i+countr_zero(layer.d[i]);
                layer.d[i]&=layer.d[i]-1;
                layer.subtract(neighbors[x]);
                rest.disable(x);
                if(idx>=need)stack[n++]=x;
            }
            idx++;
        }
        while(n){
            int x=stack[--n];
            available.disable(x);
            answer[target-need]=words[x];
            if(need==1){complete();continue;}
            Set next=available.meet(neighbors[x]);
            if(next.enough(need-1))recurse(next,need-1);
        }
    }
    void solve(Bits possible,int size){
        int blocks[B],counts[B],m=0,n=0;
        for(int j=0;j<int(B);j++)if(possible.d[j]){
            blocks[m]=j;counts[m++]=popcount(possible.d[j]);
        }
        possible.each([&](int v){words[n++]=v;});
        assert(size==n&&size<=64*W);
        Set start;
        for(int i=0;i<n;i++){
            start.d[i/64]|=U(1)<<(i%64);
            int h=0;
            Set& out=neighbors[i];out=Set{};
            auto& row=g[words[i]];
            for(int j=0;j<m;j++){
                int k=blocks[j];
                U x=pack_selected(row.d[k],possible.d[k]);
                out.d[h/64]|=x<<(h%64);
                if((h%64)+counts[j]>64)out.d[h/64+1]|=x>>(64-h%64);
                h+=counts[j];
            }
            assert(h==n);
            if(i==0||i==n/2)for(int j=0;j<n;j++)
                assert(int((out.d[j/64]>>(j%64))&1)==g[words[i]].at(words[j]));
        }
        found=0;
        recurse(start,target-K);
        assert(found==(target==20));
    }
};
template<int W>void plan(Bits p,int n){
    if(W*64>=n){
        static Clique<W> q;
        q.solve(p,n);
    }else{
        if constexpr(W<8)plan<W+1>(p,n);
        else if constexpr(W<256)plan<W*2>(p,n);
        else throw runtime_error("overflow");
    }
}
void status(int family,U masks,U all){
    cout<<"sample "<<family<<" anchors "<<roots<<" subsets "<<masks
        <<" all "<<all<<" pool "<<capacity<<" peak "<<maximum<<" visits "<<steps
        <<" total "<<checks<<" expected "<<success<<" alternatives "<<different_count<<endl;
}
int main(int argc,char**argv){
    if(argc!=5)return 2;
    K=stoi(argv[1]);target=stoi(argv[2]);
    int which=stoi(argv[3]);U limit=stoull(argv[4]);
    assert(K>=1&&K<20&&target>=20&&target<=21&&which>=0&&which<=2);
    graph(true);
    for(int run=0;run<2;run++){
        reference_words.clear();typed.clear();
        for(int i=0;i<20;i++){
            string token;cin>>token;assert(cin);
            reference_words.push_back(word(token));typed.add(reference_words.back());
        }
        if(which!=2&&which!=run)continue;
        assert(correct(reference_words)&&typed.size()==20);
        sort(reference_words.begin(),reference_words.end(),greater<>());
        array<int,4> p={0,1,2,3};
        vector<Perm> sym;
        do{for(bool r:{true,false}){
            Perm tab;
            bool legal=true;
            for(int i=0;i<20;i++){
                int z=act(reference_words[i],p,r);
                auto it=find(reference_words.begin(),reference_words.end(),z);
                if(it==reference_words.end()){legal=false;break;}
                tab[i]=it-reference_words.begin();
            }
            if(legal)sym.push_back(tab);
        }}while(next_permutation(p.begin(),p.end()));
        assert(sym.size()==4);
        vector<bool> seen(1<<20,false);
        U all=0,masks=0;
        steps=checks=success=different_count=capacity=roots=0;maximum=0;
        for(unsigned current=0;current<(1u<<20);current++)if(popcount(current)==K){
            all++;
            if(seen[current])continue;
            for(auto& tab:sym){
                unsigned key=0;
                for(int j=0;j<20;j++)if(current>>j&1)key|=1u<<tab[j];
                if(!seen[key]){masks++;seen[key]=true;}
            }
            assert(seen[current]);
            Bits pool;pool.fillall();
            int n=0;
            for(int j=0;j<20;j++)if(current>>j&1){
                int x=reference_words[j];answer[n++]=x;pool.meet(g[x]);
            }
            int size=pool.size();
            assert(n==K&&size>=20-K);
            if(size>=target-K)plan<1>(pool,size);
            capacity+=size;maximum=max(maximum,size);
            roots++;
            if(roots%2500==0)status(run,masks,all);
            if(roots==limit){
                status(run,masks,all);cout<<"sample limit"<<endl;return 0;
            }
        }
        assert(all==masks);
        cout<<"END ";status(run,masks,all);
    }
    cout<<"PASS all representatives"<<endl;
}
