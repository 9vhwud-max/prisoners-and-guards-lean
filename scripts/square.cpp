// Exact half-dependent kings on an ordinary square. C++17; no solver.
// A level j is the next cell of a *pair* of rows. Symbol a+2b reads
// bit a of the older row, bit b of the newer one. An edge is a suffix
// function plus an additive constant. Edge 0 is minus infinity.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <stdexcept>
#include <string>
#include <utility>
#include <vector>

using namespace std;
using U=uint32_t;
using L=uint64_t;
using Node=array<U,4>;
static constexpr U mask=(1u<<24)-1;
static int val(U a){int t=a>>24;return t>=128?t-256:t;}
static U id(U a){return a&mask;}
static U add(U a,int x){
    if(!a)return 0;
    int t=val(a)+x;
    if(t>=128||t< -128)throw runtime_error("edge overflow");
    return a+(U(x)<<24);
}
static L mix(L x) {
    x ^= x>>30; x*=0xbf58476d1ce4e5b9ULL;x^=x>>27;
    x*=0x94d049bb133111ebULL; return x^(x>>31);
}
static U hash4(const Node &v){
    return U(mix((L(v[0])<<32)|v[1])^mix(((L(v[2])<<32)|v[3])+17));
}
// Direct-mapped memo: an eviction costs time only. Test the whole key.
struct Memo{
    vector<L> keys;
    vector<U> values;
    size_t last;
    explicit Memo(int bits): keys(size_t(1)<<bits),values(keys.size()),last(keys.size()-1) {}
    void reset(){fill(keys.begin(),keys.end(),0);}
    bool find(L key,U &result)const{
        auto h=mix(key)&last;
        if(keys[h]!=key)return false;
        result=values[h];return true;
    }
    void store(L key,U result){
        auto h=mix(key)&last;
        keys[h]=key;values[h]=result;
    }
};

struct Level {
    vector<Node> g{Node{},Node{}};
    vector<U> index, cache;
    void reserve_index(){
        index.assign(index.empty()?16:2*index.size(),0);
        U m=U(index.size()-1);
        for(U i=2;i<g.size();i++){
            U h=hash4(g[i])&m;
            while(index[h])h=(h+1)&m;
            index[h]=i;
        }
    }
    // Removing suffix bits never makes a test fail. Every nonempty
    // node therefore has a finite 00 arc. Anchor its weight at zero.
    U make(Node x){
        if(!x[0]){
            if(x[1]||x[2]||x[3])throw runtime_error("not hereditary");
            return 0;
        }
        int t=val(x[0]);
        for(auto &e:x)e=add(e,-t);
        if(3*g.size()>=2*index.size())reserve_index();
        U m=U(index.size()-1),h=hash4(x)&m;
        while(index[h]){
            if(g[index[h]]==x)return add(index[h],t);
            h=(h+1)&m;
        }
        if(g.size()>mask)throw runtime_error("node overflow");
        index[h]=U(g.size());
        g.push_back(x);
        return add(index[h],t);
    }
};

struct Graph {
    int n,base=0;
    vector<Level> v;
    Memo &memo;
    Graph(int n,Memo &memo):n(n),v(n+1),memo(memo){}
    void blank(){
        for(int j=0;j<n;j++)v[j].g[1]={1,1,1,1};
    }
    // Pointwise maximum of the two suffix functions. The common
    // offset is irrelevant for memoization, but retained on return.
    U maximum(int j,U a,U b){
        if(!a)return b;
        if(!b)return a;
        if(id(a)==id(b))return val(a)>val(b)?a:b;
        if(val(a)<val(b)||(val(a)==val(b)&&a<b))swap(a,b);
        int t=val(a);a=id(a);b=add(b,-t);
        L key=(L(j)<<56)|(L(a)<<32)|b;
        U c;
        if(memo.find(key,c))return add(c,t);
        auto &here=v[j];
        Node out;
        for(int z=0;z<4;z++)
            out[z]=maximum(j+1,here.g[a][z],add(here.g[id(b)][z],val(b)));
        c=here.make(out);
        memo.store(key,c);
        return add(c,t);
    }
    // From F_k(a,b) to F_{k+1}(b,c), paying for a exactly once.
    // left = sum of the preceding vertical triple; cap = how much
    // the preceding centre still permits in this triple (3 if free).
    U sweep(const Graph &prev,bool top,int j,U p,int left,int cap){
        if(j==n)return 1;
        auto &here=v[j];
        U &slot=here.cache[16*p+left*4+cap];
        if(slot!=UINT32_MAX)return slot;
        Node out{};
        for(int bc=0;bc<4;bc++){
            int b=bc&1,c=bc>>1;
            for(int a=0;a<=(top?0:1);a++){
                int s=a+b+c;
                if(s>cap)continue;
                int area=(top?2:3)*(1+(j>0)+(j+1<n));
                int rem=b?min(3,(area+1)/2-left-s):3;
                if(rem<0)continue;
                U u=prev.v[j].g[p][a+2*b];
                if(!u)continue;
                U e=add(sweep(prev,top,j+1,id(u),s,rem),val(u)+a);
                out[bc]=maximum(j+1,out[bc],e);
            }
        }
        return slot=here.make(out);
    }
    void step(const Graph &prev,bool top,int k){
        memo.reset();
        for(int j=0;j<n;j++)v[j].cache.assign(16*prev.v[j].g.size(),UINT32_MAX);
        U r=sweep(prev,top,0,1,0,3);
        if(!r)throw runtime_error("empty layer");
        base=prev.base+val(r);
        // Remove intermediate max nodes no longer reachable from r.
        for(auto &l:v){
            vector<U>().swap(l.cache);vector<U>().swap(l.index);
        }
        vector<U> curr(1,id(r));
        size_t kept=0;
        for(int j=0;j<n;j++){
            auto &g=v[j].g;
            vector<U> mp(v[j+1].g.size()),next;
            vector<Node> out(1);
            for(U i:curr){
                Node t=g[i];
                for(auto &e:t)if(e){
                    if(!mp[id(e)]){next.push_back(id(e));mp[id(e)]=U(next.size());}
                    e=add(mp[id(e)],val(e));
                }
                out.push_back(t);
            }
            kept+=curr.size();
            out.swap(g);
            curr.swap(next);
        }
        printf("k=%d anchor=%d nodes=%zu\n",k,base,kept);
        fflush(stdout);
    }
    // Independent optimistic budgets for each continuation. charge r/2
    // per one in the older row, (2-r)/2 per one in the newer row.
    using Bounds=array<int,3>;
    vector<vector<Bounds>> bounds;
    void budgets(){
        bounds.resize(n+1);
        bounds[n].resize(2);
        for(int j=n-1;j>=0;--j){
            bounds[j].resize(v[j].g.size());
            for(size_t p=1;p<v[j].g.size();p++){
                for(int z=0;z<4;z++){
                    U e=v[j].g[p][z];
                    if(!e)continue;
                    for(int r=0;r<3;r++)
                        bounds[j][p][r]=max(bounds[j][p][r],
                            bounds[j+1][id(e)][r]+2*val(e)+r*(z&1)+(2-r)*(z>>1));
                }
            }
        }
    }
    int best=-1;
    pair<U,U> bits{};
    // Search a pair of diagrams synchronously. The upper estimate is
    // valid for each r: on a matched suffix the two charges sum to its
    // actual population. A repeated pair needs only the largest prefix.
    void meet(const Graph &z,int j,U p,U q,int score,U b,U c){
        if(j==n){
            if(score>best){best=score;bits={b,c};}
            return;
        }
        for(int r=0;r<3;r++)
            if(2*score+bounds[j][p][r]+z.bounds[j][q][r]<2*(best+1))return;
        L key=(L(j)<<48)|(L(p)<<24)|q;
        U hit;
        if(memo.find(key,hit)&&int(hit)>=score+8192)return;
        memo.store(key,U(score+8192));
        for(int x=3;x>=0;--x){
            U u=v[j].g[p][x], w=z.v[j].g[q][(x>>1)+2*(x&1)];
            if(u&&w)meet(z,j+1,id(u),id(w),score+val(u)+val(w)+(x&1)+(x>>1),
                           b|(U(x&1)<<j),c|(U(x>>1)<<j));
        }
    }
    int value(U b,U c)const{
        int s=base;U p=1;
        for(int j=0;j<n;j++){
            U e=v[j].g[p][((b>>j)&1)+2*((c>>j)&1)];
            if(!e)return -9999;
            s+=val(e);p=id(e);
        }
        return s;
    }
    // Find one predecessor, using a column-wise traversal on the small diagram.
    bool recover(U b,U c,int j,U p,int left,int cap,int need,U &row)const{
        if(j==n)return need==0;
        int bit=(b>>j)&1;
        for(int a=1;a>=0;a--){
            int s=a+bit+int((c>>j)&1);
            int rem=bit?min(3,(j==0||j+1==n?3:5)-left-s):3;
            U e=v[j].g[p][a+2*bit];
            if(e&&s<=cap&&rem>=0&&recover(b,c,j+1,id(e),s,rem,need-a-val(e),row)){
                row|=U(a)<<j;return true;
            }
        }
        return false;
    }
    void save(FILE *f,int k)const{
        fprintf(f,"%d %d\n",k,base);
        for(int j=0;j<n;j++){
            fprintf(f,"%zu\n",v[j].g.size()-1);
            for(size_t i=1;i<v[j].g.size();i++){
                const Node &t=v[j].g[i];
                fprintf(f,"%u %u %u %u\n",t[0],t[1],t[2],t[3]);
            }
        }
    }
};
static vector<U> half(const vector<Graph>& g,int k,U b,U c){
    vector<U> rows{b};
    for(;k>1;k--){
        int need=g[k].value(b,c)-g[k-1].base;
        U a=0;
        if(!g[k-1].recover(b,c,0,1,0,3,need,a))throw runtime_error("no predecessor");
        rows.push_back(a);c=b;b=a;
    }
    return rows;
}
static void verify(int n,int score,const vector<U>& y){
    int count=0;
    if(int(y.size())!=n)throw runtime_error("wrong height");
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){
        if(!((y[i]>>j)&1))continue;
        int deg=0,seen=0;count++;
        for(int a=max(0,i-1);a<=min(n-1,i+1);a++)
            for(int b=max(0,j-1);b<=min(n-1,j+1);b++)if(a!=i||b!=j){
                deg++;seen+=(y[a]>>b)&1;
            }
        if(2*seen>deg)throw runtime_error("illegal witness");
    }
    if(score!=count)throw runtime_error("wrong witness score");
}
int main(int argc,char **argv)try{
    if(argc<2||argc>3)throw runtime_error("usage: square SIDE [certificate.txt]");
    int n=stoi(argv[1]);
    if(n<2||n>24)throw runtime_error("implemented range: 2..24; larger orders may exhaust memory");
    Memo memo(min(22,n+3));
    int h=(n+1)/2;
    vector<Graph> g;
    g.reserve(h+1);
    g.emplace_back(n,memo);g[0].blank();
    for(int k=1;k<=h;k++){
        g.emplace_back(n,memo);
        g[k].step(g[k-1],k==1,k);
    }
    memo.reset();
    auto &a=g[h],&b=g[n-h];
    a.budgets();
    if(n%2)b.budgets();
    a.meet(b,0,1,1,a.base+b.base,0,0);
    int s=a.best;
    auto seam=a.bits;
    auto board=half(g,h,seam.first,seam.second);
    reverse(board.begin(),board.end());
    auto other=half(g,n-h,seam.second,seam.first);
    board.insert(board.end(),other.begin(),other.end());
    verify(n,s,board);
    for(U row:board){
        for(int x=0;x<n;x++)putchar(((row>>x)&1)?'#':'.');
        putchar('\n');
    }
    if(argc==3){
        FILE *f=fopen(argv[2],"w");
        if(!f)throw runtime_error("cannot open certificate");
        fprintf(f,"%d %d\n",n,s);
        for(U row:board)fprintf(f,"%u\n",row);
        for(int k=1;k<=h;k++)g[k].save(f,k);
        int bad=ferror(f);
        if(fclose(f)||bad)throw runtime_error("certificate write error");
    }
    printf("P(%d)=%d\n",n,s);
    return 0;
}catch(const exception &e){
    fprintf(stderr,"%s\n",e.what());
    return 1;
}