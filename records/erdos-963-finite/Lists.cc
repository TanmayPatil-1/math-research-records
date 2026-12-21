// Classify large sets with no six having different equal-cardinality sums.
// Greedy increasing order. Each selected or rejected label is an affine form
// on five variables. The only recursive state is a homogeneous row space.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <ctime>
#include <iostream>
#include <numeric>
#include <set>
#include <map>
#include <vector>
using namespace std;
using I=long long;
using V=array<I,5>;
using Matrix=array<V,5>;
using Index=array<int,6>;
V plusmul(V a,const V& b,I k=1){
    for(int j=0;j<5;j++)a[j]+=k*b[j];
    return a;
}
V reduced(V a){
    I g=0;
    for(I c:a)g=gcd(g,c);
    for(I c:a)if(c){if(c<0)g=-g;break;}
    if(g)for(I& c:a)c/=g;
    return a;
}
bool possible(const V& a){
    I s=0,mn=0,mx=0,v=0;
    for(int i=4;i>=0;--i){
        s+=a[i];mn=min(s,mn);mx=max(s,mx);v=max(v,abs(a[i]));
    }
    assert(!s);
    return mn<0&&mx>0&&v>1;
}
struct Space{
    Matrix rows{};
    int rank=0;
    V mod(V x) const {
        for(int i=0;i<5;i++)if(rows[i][i]&&x[i]){
            I u=x[i],p=rows[i][i];
            for(int j=0;j<5;j++)x[j]=p*x[j]-u*rows[i][j];
            x=reduced(x);
        }
        return reduced(x);
    }
    bool insert(const V& x){
        assert(rank<3&&x!=V{});
        int k=0;while(!x[k])k++;
        assert(!rows[k][k]&&x[k]>0);
        for(int i=0;i<5;i++)if(rows[i][k]){
            I u=rows[i][k];
            for(int j=0;j<5;j++)rows[i][j]=rows[i][j]*x[k]-u*x[j];
            rows[i]=reduced(rows[i]);
            if(!possible(rows[i]))return false;
        }
        rows[k]=x;
        ++rank;
        return true;
    }
    // Each column here is a vector in the kernel of the recorded equations.
    Matrix basis()const{
        Matrix y{};
        for(int k=0;k<5;k++)if(!rows[k][k]){
            I l=1;
            for(int j=0;j<5;j++)if(rows[j][j])l=lcm(l,rows[j][j]);
            y[k][k]=l;
            for(int j=0;j<5;j++)if(rows[j][j])y[j][k]=-rows[j][k]*(l/rows[j][j]);
        }
        return y;
    }
};
int n,last[45];
array<V,45> labels;
vector<Index> tests;
vector<Index> signs;
set<Matrix> visited;
long long nodes[4],leaves[4];
// Intersections on degree lists of free five-element subsets.
long long checked[4],lowered[4];
using Five=array<int,5>;
using Fifteen=array<V,15>;
using Ring=array<V,45>;
vector<Five> fives;

Fifteen triple(const Ring& a,Five t){
    V s{};
    for(int x:t)s=plusmul(s,a[x]);
    Fifteen P;
    int k=0;
    for(int i=0;i<5;i++)for(int j=i;j<5;j++)P[k++]=plusmul(plusmul(s,a[t[i]],-1),a[t[j]],-1);
    sort(P.begin(),P.end());
    return P;
}
vector<V> dependencies(const Ring& a,Five t){
    vector<V> W;
    W.reserve(15);
    for(int j:t){
        int b[4],n=0;
        for(int x:t)if(x!=j)b[n++]=x;
        for(int k=1;k<=3;k++){
            V v=a[b[0]];
            for(int i=1;i<=3;i++)v=plusmul(v,a[b[i]],i==k?1:-1);
            W.push_back(v);
        }
    }
    return W;
}

int icap,jcap,both;
using VS=vector<V>;

set<Matrix> more;
struct Row{
    Five f;
    VS B,C,A;
};
int intersection(const VS& A,const VS& B){
    int k=0;
    for(auto x:A)k+=binary_search(B.begin(),B.end(),x);
    return k;
}
void normalize(VS& A){
    sort(A.begin(),A.end());A.erase(unique(A.begin(),A.end()),A.end());
}
VS quadruples(const Ring& a,const Five& f){
    V s{};
    for(int i:f)s=plusmul(s,a[i]);
    VS B;
    for(int i:f)B.push_back(plusmul(s,a[i],-1));
    normalize(B);return B;
}
VS twos(const Ring& a, Five q) {
    V s{};
    for(int j:q)s=plusmul(s,a[j]);
    VS A;
    for(int j:q)for(int k:q)if(j!=k){
        if(j<k)A.push_back(plusmul(a[j],a[k]));
        A.push_back(plusmul(plusmul(s,a[j],-2),a[k],-1));
    }
    normalize(A);return A;
}
void refine(const Space& w,const vector<int>& pick){
    if(!more.insert(w.rows).second)return;
    ++checked[w.rank];
    auto base=w.basis();
    Ring a{};
    for(int j:pick)for(int i=0;i<5;i++)a[j]=plusmul(a[j],base[i],labels[j][i]);
    for(int j=0;j<n;j++)for(int h=0;h<j;h++)if(a[pick[h]]==a[pick[j]])return;
    Five root{0,1,2,3,4};
    for(auto v:dependencies(a,root))if(v==V{})return;
    if(w.rank==3){
        int j=0;while(a[4][j]==a[0][j])++j;
        I s=a[4][j]>a[0][j]?1:-1;
        for(int i:pick)if(i&&(n!=8||i<5)&&s*(a[i][j]-a[last[i]][j])<=0)return;
    }
    vector<Row> R;
    VS own,other,paired;
    bool first=true,seen=false;
    set<V> choices;
    I l=1;
    for(int i=0;i<5;i++)if(base[i][i])l=lcm(l,base[i][i]);
    auto add=[&](V v){
        for(int i=0;i<5;i++)if(base[i][i])v[i]*=l/base[i][i];else assert(!v[i]);
        v=reduced(v);assert(v!=V{});
        if(possible(v))choices.insert(v);
    };
    auto loss=[&](const Five& f){
        for(auto v:dependencies(a,f))add(v);
    };
    auto narrow=[&](VS& cand,const VS& next){
        VS meet;
        set_intersection(cand.begin(),cand.end(),next.begin(),next.end(),back_inserter(meet));
        if(cand.size()==meet.size())return false;
        if(w.rank<3)for(auto u:cand)if(!binary_search(next.begin(),next.end(),u))
            for(auto v:next)add(plusmul(u,v,-1));
        cand.swap(meet);return true;
    };
    auto done=[&](){
        return !first && (n==8||seen) && int(own.size())<=icap && int(other.size())<=jcap &&
            int(own.size()+other.size())<=both && (n<12||paired.empty());
    };
    for(auto ix:fives){
        Five f;for(int i=0;i<5;i++)f[i]=pick[ix[i]];
        bool ok=true;
        for(auto u:dependencies(a,f))if(u==V{}){ok=false;break;}
        if(!ok)continue;
        auto c=triple(a,f);
        Row A{f,quadruples(a,f),VS(c.begin(),c.end()),{}};
        normalize(A.C);
        if(first){first=false;own=A.C;if(w.rank<3)loss(f);}
        else if(narrow(own,A.C)&&w.rank<3)loss(f);
        if(n>=9){
            A.A=twos(a,f);
            for(const auto& B:R){
                if(intersection(A.B,B.B))continue;
                VS un;
                set_union(A.A.begin(),A.A.end(),B.A.begin(),B.A.end(),back_inserter(un));
                bool use=!seen;
                if(!seen)other=un;
                else if(narrow(other,un))use=true;
                if(n>=12){
                    un.clear();
                    set_union(A.C.begin(),A.C.end(),B.C.begin(),B.C.end(),back_inserter(un));
                    if(!seen)paired=un;
                    else if(narrow(paired,un))use=true;
                }
                seen=true;
                if(!use)continue;
                if(w.rank<3){
                    loss(f);loss(B.f);
                    for(auto x:A.B)for(auto y:B.B)add(plusmul(x,y,-1));
                }
                if(done())break;
            }
        }
        if(done())break;
        R.push_back(A);
    }
    if(!done()){
        cout<<"Not certified at rank "<<w.rank<<" sizes "<<own.size()<<" "<<other.size()<<" "<<paired.size()<<endl;
        for(int j:pick){for(auto c:a[j])cout<<c<<" ";cout<<endl;}
        abort();
    }
    for(const auto& x:choices){
        Space v=w;
        if(v.insert(x)&&!more.count(v.rows)){
            ++lowered[w.rank];refine(v,pick);
        }
    }
}
void setup(){
    assert(8<=n&&n<=13);
    int icaps[]={9,5,4,0,0,0}, jcaps[]={0,19,13,11,7,3};
    icap=icaps[n-8];jcap=jcaps[n-8];
    both=n==10?13:icap+jcap;
    for(int i=4;i<n;i++)for(int j=3;j<i;j++)for(int k=2;k<j;k++)
        for(int l=1;l<k;l++)for(int m=0;m<l;m++)fives.push_back({m,l,k,j,i});
    assert(fives.size()==(unsigned(n*(n-1)*(n-2)*(n-3)*(n-4)/120)));
    reverse(fives.begin(),fives.end());
}

void examine(const Space& w,const vector<int>& pick){
    ++nodes[w.rank];
    auto base=w.basis();
    V a[45]{};
    for(int j:pick)for(int i=0;i<5;i++)a[j]=plusmul(a[j],base[i],labels[j][i]);
    for(int j=0;j<n;j++)for(int h=0;h<j;h++)if(a[pick[h]]==a[pick[j]])return;
    for(int i=0;i<5;i++)for(int j=0;j<i;j++)
      for(int k=0;k<i;k++)for(int l=0;l<k;l++)
        if(plusmul(a[i],a[j])==plusmul(a[k],a[l]))return;
    if(w.rank==3){
        int j=0;while(a[4][j]==a[0][j])++j;
        I s=a[4][j]>a[0][j]?1:-1;
        for(int i:pick)if(i&&(n!=8||i<5)&&s*(a[i][j]-a[last[i]][j])<=0)return;
    }
    for(auto t:tests){
        bool collision=false;
        for(const auto& e:signs){
            V b{};
            for(int j=0;j<6;j++)if(e[j])b=plusmul(b,a[pick[t[j]]],e[j]);
            if(b==V{}){collision=true;break;}
        }
        if(collision)continue;
        if(w.rank==3)return;
        for(const auto& e:signs){
            V b{};
            for(int j=0;j<6;j++)if(e[j])b=plusmul(b,labels[pick[t[j]]],e[j]);
            b=w.mod(b);
            if(!possible(b))continue;
            Space v=w;
            if(v.insert(b)&&visited.insert(v.rows).second)examine(v,pick);
        }
        return;
    }
    ++leaves[w.rank];
    refine(w,pick);
}
int main(int argc,char**argv){
    assert(argc==2);
    n=atoi(argv[1]);assert(8<=n&&n<=13);
    setup();
    for(int i=0;i<5;i++){labels[i][i]=1;last[i]=i-1;}
    int t=5;
    for(int k=2;k<5;k++)for(int j=1;j<k;j++)for(int i=0;i<j;i++){
        labels[t][k]=labels[t][j]=1; labels[t][i]=-1; last[t++]=k;
    }
    assert(t==15);
    labels[15]={-1,-1,1,1,1};
    labels[16]={-1,1,-1,1,1};
    labels[17]={-1,1,1,1,-1};
    for(int j=15;j<=18;j++)last[j]=4;
    if(n==8){
        t=5;
        for(int i=0;i<5;i++)for(int j=0;j<5;j++)for(int k=0;k<j;k++)if(i!=j&&i!=k){
            labels[t]=V{};
            labels[t][j]=labels[t][k]=1;
            labels[t][i]=-1;
            ++t;
        }
        for(int j=0;j<5;j++)for(int k=0;k<j;k++){
            labels[t].fill(1);labels[t][j]=labels[t][k]=-1;
            ++t;
        }
        assert(t==45);
    }
    for(int m=1;m<729;m++){
        int p=m,s=0,cnt=0,first=0;
        Index e{};
        for(int j=0;j<6;j++){
            int x=p%3;p/=3;if(x==2)x=-1;
            if(!first)first=x;
            s+=x;cnt+=x!=0;e[j]=x;
        }
        if(s==0&&first==1&&cnt>=4)signs.push_back(e);
    }
    assert(signs.size()==55);
    for(int i=5;i<n;i++)for(int j=4;j<i;j++)for(int k=3;k<j;k++)
      for(int l=2;l<k;l++)for(int h=1;h<l;h++)for(int g=0;g<h;g++)
        if(j>=5)tests.push_back({g,h,l,k,j,i});
    int count=0;
    if(n==8){
        for(int i=7;i<45;i++)for(int j=6;j<i;j++)for(int k=5;k<j;k++){
            visited.clear();more.clear();
            examine({},{0,1,2,3,4,k,j,i});
            ++count;
            if(count%500==0)cout<<"patterns "<<count<<endl;
        }
    }else for(int m=0;m<(1<<14);m++)if(__builtin_popcount((unsigned)m)==n-5){
        for(int s=1;s>=-1;s-=2){
            if(s<0&&!(m&(1<<13)))continue;
            labels[18]={s,-s,-s,s,1};
            vector<int> pick{0,1,2,3,4};
            for(int i=18;i>=5;--i)if(m&(1<<(i-5)))pick.push_back(i);
            visited.clear(); more.clear();
            examine({},pick);
            ++count;
            if(count%500==0)cout<<"patterns "<<count<<endl;
        }
    }
    cout<<"bounds "<<icap<<" "<<jcap<<" "<<both<<" paired-empty "<<(n>=12)<<" checked";
    for(auto z:checked)cout<<" "<<z;
    cout<<" reductions";for(auto z:lowered)cout<<" "<<z;
    cout<<endl;
    cout<<"complete "<<n<<" cases "<<count<<" nodes";
    for(auto x:nodes)cout<<" "<<x;
    cout<<" families";
    for(auto x:leaves)cout<<" "<<x;
    cout<<endl;
}
