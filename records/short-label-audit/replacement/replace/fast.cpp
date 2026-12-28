// Direct search over all codes retaining exactly k words of a supplied example.
// The remaining words are unrestricted except that none belongs to the example.
#include "../symmetry/review.hpp"
#include <fstream>
#include <memory>
#include <stdexcept>
using U=uint64_t;
using Perm=array<int,20>;
U calls=0,pools=0,original=0,candidates=0,live=0,largest=0;
int goal=20;
Tally tally;
vector<int> chosen;
struct Action{
    unsigned masks[2][1024]{};
    explicit Action(Perm p){
        for(int i=0;i<2;i++)for(unsigned y=1;y<1024;y++)
            masks[i][y]=masks[i][y&(y-1)]|(1u<<p[i*10+countr_zero(y)]);
    }
    unsigned operator()(unsigned x)const{return masks[0][x&1023]|masks[1][x>>10];}
};
struct Source{
    vector<int> C;
    vector<Action> group;
    Row allowed;
    Source(istream& in){
        allowed.fill(~U(0));
        for(int i=0;i<20;i++){
            string w;in>>w;assert(in&&w.size()==7);
            int u=0;for(char c:w){assert('0'<=c&&c<='3');u=4*u+(c-'0');}
            for(int z:C)assert(neighbor(u,z));
            C.push_back(u);
            allowed[u/64]^=U(1)<<(u%64);
        }
        for(auto& p:substitutions)for(bool r:{false,true}){
            Perm a;
            bool ok=true;
            for(int i=0;i<20;i++){
                int x=moved(C[i],p,r);
                int j=find(C.begin(),C.end(),x)-C.begin();
                if(j==20){ok=false;break;}
                a[i]=j;
            }
            if(ok)group.emplace_back(a);
        }
        assert(group.size()==4);
    }
    bool canonical(unsigned x){
        for(auto& p:group)if(p(x)<x)return false;
        return true;
    }
    vector<int> bucket(unsigned x){
        chosen.clear();
        Row a=allowed;
        for(;x;x&=x-1){
            int v=C[countr_zero(x)];
            chosen.push_back(v);
            for(int i=0;i<LIMIT/64;i++)a[i]&=edge[v][i];
        }
        vector<int> out;
        for(int i=0;i<LIMIT/64;i++)
            for(U m=a[i];m;m&=m-1)out.push_back(64*i+countr_zero(m));
        return out;
    }
};

int ordering=1;bool backward=true;
template<int W>struct BinaryGraph{
    using Bits=array<U,W>;
    int id[64*W];
    Bits adj[64*W];
    static int count(const Bits& p){
        int c=0;for(U v:p)c+=popcount(v);return c;
    }
    void visit(Bits p,int size,int need){
        calls++;
        if(need==0){
            tally.report(chosen);return;
        }
        Bits r=p;
        for(int i=1;i<need;i++){
            Bits q=r;
            for(int j=0;j<W;j++)while(q[j]){
                if(--size+i<need)return;
                int v=j*64+countr_zero(q[j]);
                U z=U(1)<<(v%64);
                r[j]^=z;q[j]^=z;
                for(int k=0;k<W;k++)q[k]&=~adj[v][k];
            }
        }
        for(int h=0;h<W;h++){
            int j=backward?W-1-h:h;
            while(r[j]){
                int v=j*64+(backward?63-countl_zero(r[j]):countr_zero(r[j]));
                U bit=U(1)<<(v%64);
                r[j]^=bit;p[j]^=bit;
                Bits child;
                for(int k=0;k<W;k++)child[k]=p[k]&adj[v][k];
                int left=count(child);
                if(left<need-1)continue;
                chosen.push_back(id[v]);visit(child,left,need-1);chosen.pop_back();
            }
        }
    }
    void run(const vector<int>& data){
        int n=int(data.size());assert(n<=W*64);
        Bits p{};
        for(int i=0;i<n;i++){
            id[i]=data[i];adj[i].fill(0);
            p[i/64]|=U(1)<<(i%64);
            for(int j=0;j<i;j++)if(neighbor(id[i],id[j])){
                adj[i][j/64]|=U(1)<<(j%64);
                adj[j][i/64]|=U(1)<<(i%64);
            }
        }
        visit(p,n,goal-int(chosen.size()));
    }
};
template<int W>void compute(const vector<int>& data){
    if(data.size()<=W*64){
        static BinaryGraph<W> work;
        work.run(data);
    }else{
        if constexpr(W<4)compute<W+1>(data);
        else if constexpr(W<16)compute<W+4>(data);
        else if constexpr(W<256)compute<2*W>(data);
        else throw logic_error("outside graph");
    }
}
void prepare(vector<int>& data){
    if(!ordering)return;
    const int n=data.size();
    vector<int> score(n),index(n);
    iota(index.begin(),index.end(),0);
    for(int i=0;i<n;i++)for(int j=0;j<i;j++)if(neighbor(data[i],data[j])){
        ++score[i];++score[j];
    }
    if(ordering==3){
        for(int i=n-1;i>0;i--){
            int best=i;
            for(int j=i-1;j>=0;j--)if(score[index[j]]<score[index[best]])best=j;
            swap(index[i],index[best]);
            int x=data[index[i]];
            for(int j=0;j<i;j++)score[index[j]]-=neighbor(x,data[index[j]]);
        }
    }else{
        stable_sort(index.begin(),index.end(),[&](int a,int b){return ordering==1?score[a]>score[b]:score[a]<score[b];});
    }
    vector<int> tmp;
    for(int x:index)tmp.push_back(data[x]);
    data.swap(tmp);
}
void stat(int family,int k,U index){
    cout<<"family "<<family<<" retained "<<k<<" index "<<index<<" total "<<original
        <<" branches "<<pools<<" possible "<<candidates<<" max "<<largest
        <<" live "<<live<<" nodes "<<calls<<" accepted "<<tally.visits
        <<" classes "<<tally.representatives.size()<<endl;
}
int main(int argc,char**argv){
    if(argc!=9)return 2;
    ordering=stoi(argv[7]);backward=stoi(argv[8]);
    int lo=stoi(argv[1]),hi=stoi(argv[2]),which=stoi(argv[3]);
    goal=stoi(argv[4]);unsigned start=stoul(argv[5]),cap=stoul(argv[6]);
    assert(1<=lo&&lo<=hi&&hi<=20&&0<=which&&which<3&&(goal==20||goal==21));
    make_graph();
    for(int family=0;family<2;family++){
        Source source(cin);
        if(which!=2&&which!=family)continue;
        for(int k=hi;k>=lo;k--){
            pools=original=candidates=live=largest=calls=0;
            U i=0;
            for(unsigned x=0;x<(1u<<20);x++)if(popcount(x)==k){
                original++;
                if(!source.canonical(x))continue;
                if(i++<start)continue;
                if(pools>=cap){stat(family,k,i-1);cout<<"CAPPED"<<endl;return 0;}
                pools++;
                auto data=source.bucket(x);
                candidates+=data.size();largest=max<U>(largest,data.size());
                if(data.size()+k>=unsigned(goal)){
                    live++;prepare(data);compute<1>(data);
                }
                if(pools%5000==0)stat(family,k,i);
            }
            cout<<"END ";stat(family,k,i);
        }
    }
    cout<<"COMPLETE "<<tally.visits<<" "<<tally.representatives.size()<<endl;
}
