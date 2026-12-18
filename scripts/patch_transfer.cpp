// Max-plus transfer for a diagonal strip of the regular NW template.
// Called by patch_search.py. Input: width, maximum periods, then ten
// strings of width+8 binary digits (four frozen cells at each end).
// Memory: one signed byte per ordered pair of w-bit rows. Neither
// unreachable scores nor potentially overflowing additions are clipped.
#include <algorithm>
#include <array>
#include <cstdint>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using Score = int8_t;
constexpr Score dead = -128, live = 127;
constexpr int pop3[] = {0,1,1,2,1,2,2,3};

struct Strip {
    struct Limits { vector<Score> stay, swap; };
    int w, n;
    vector<Score> dp;
    vector<int> bits;
    int frame[10] = {}, ref[10] = {};
    vector<array<Limits,3>> limits;
    Strip(int width) : w(width), n(1<<w), dp(size_t(n)*n, dead), bits(n), limits(w) {
        for (int i=1; i<n; ++i) bits[i]=bits[i>>1]+(i&1);
        for (int t=0; t<10; ++t) {
            string row;
            if (!(cin >> row) || int(row.size())!=w+8 || row.find_first_not_of("01")!=string::npos)
                throw runtime_error("invalid template row");
            int m=0;
            for (int j=0; j<w+8; ++j) m |= (row[j]-'0')<<j;
            ref[t]=(m>>4)&(n-1);
            frame[t]=m ^ (ref[t]<<4);
        }
        for (auto &p:limits) for(auto &s:p) {
            s.stay.resize(n); s.swap.resize(n);
        }
        dp[size_t(ref[9])*n+ref[8]]=0;
    }
    static bool valid(int A,int B,int C,int j) {
        int i=j+4;
        return !(B&(1<<i)) ||
            pop3[(A>>i)&7]+pop3[(B>>(i-1))&7]+pop3[(C>>(i-2))&7] <= 5;
    }
    static bool ends(int A,int B,int C,int d) {
        return valid(A,B,C,d) && valid(A,B,C,d+1);
    }
    // For an occupied middle site, k is its number of occupied horizontal
    // neighbours. The constraint on its remaining six neighbours is
    // A[j..j+2] + C[j-2..j] <= 4-k (each slice denotes a bit sum).
    // Before the j-th update the low j bits of u are row C,
    // the high w-j bits are row A. Bit j can now be forgotten.
    void prepare(int A,int C) {
        for (int j=0;j<w;++j) for(int k=0;k<3;++k) {
            auto &m=limits[j][k];
            for (int u=0;u<n;++u) {
                int l=4-k-pop3[(((u<<4)|A)>>(j+5))&3]-pop3[(((u<<4)|C)>>(j+2))&3];
                // Same old/new bit: its cost is 0 or 2; opposite: 1.
                m.stay[u]=(l>=2*((u>>j)&1))?live:dead;
                m.swap[u]=(l>=1)?live:dead;
            }
        }
    }
    template<int J> void update(Score *p,int B) {
        constexpr int d=1<<J;
        int r=(B>>(J+3))&7;
        if (r&2) {
            auto &m=limits[J][pop3[r]-1];
            for(int i=0;i<n;i+=2*d) for(int z=i;z<i+d;++z) {
                Score a=p[z], b=p[z+d], s=m.swap[z];
                p[z]=max(min(a,m.stay[z]),min(b,s));
                p[z+d]=max(min(b,m.stay[z+d]),min(a,s));
            }
        } else {
            for(int i=0;i<n;i+=2*d) for(int z=i;z<i+d;++z)
                p[z]=p[z+d]=max(p[z],p[z+d]);
        }
        if constexpr (J<14) if(J+1<w) update<J+1>(p,B);
    }
    void step(int t) {
        int A=frame[(t+8)%10], B=frame[(t+9)%10], C=frame[t];
        prepare(A,C);
        int cost=bits[ref[t]];
        for(int b=0;b<n;++b) {
            auto *p=dp.data()+size_t(b)*n;
            int row=B|(b<<4);
            bool allow[4];
            for (int k=0;k<4;++k) allow[k]=ends(A|(k<<4),row,C,-2);
            if(!allow[0]) { fill_n(p,n,dead);continue; }
            if(!allow[3]) for (int k=0;k<n;++k) if(!allow[k&3]) p[k]=dead;
            // The two left exterior centres do not use any editable bit
            // of C. The two on the right do not use any editable bit of A.
            update<0>(p,row);
            for(int k=0;k<4;++k) {
                auto first=k*(n/4);
                if(!ends(A,row,C|(first<<4),w)) { fill_n(p+first,n/4,dead);continue; }
                for(int i=first;i<first+n/4;++i) if(p[i]!=dead) {
                    int q=int(p[i])+bits[i]-cost;
                    if(q<=dead || q>live) throw runtime_error("score overflow");
                    p[i]=Score(q);
                }
            }
        }
        // Each row now reads (B,C); transpose in place for the next step.
        const int side=min(n,32);
        for(int i=0;i<n;i+=side) for(int j=i;j<n;j+=side)
            for(int b=i;b<i+side;++b) for(int c=max(b+1,j);c<j+side;++c)
                swap(dp[size_t(b)*n+c],dp[size_t(c)*n+b]);
    }
    uint64_t measure() const {
        uint64_t count=0;
        for(Score q:dp) count+=int(q)-dead;
        return count;
    }
    // A positive return is rare. Recover one witness by replaying the
    // shorter prefixes; this keeps memory independent of path length.
    void recover(int len,int score) {
        int b=ref[9], c=ref[8];
        vector<int> path(len);
        for(int at=len-1;at>=0;--at) {
            fill(dp.begin(),dp.end(),dead);
            dp[size_t(ref[9])*n+ref[8]]=0;
            for(int j=0;j<at;++j) step(j%10);
            int t=at%10;
            path[at]=b;
            score-=bits[b]-bits[ref[t]];
            bool found=false;
            for(int a=0;a<n;++a) {
                int z=dp[size_t(c)*n+a];
                if(z==dead || z!=score) continue;
                bool ok=true;
                for(int j=-2;j<w+2;++j)
                    if(!valid(frame[(t+8)%10]|(a<<4),frame[(t+9)%10]|(c<<4),
                              frame[t]|(b<<4),j)) { ok=false;break; }
                if(ok) { b=c;c=a;found=true;break; }
            }
            if(!found) throw runtime_error("no predecessor");
        }
        if(b!=ref[9] || c!=ref[8] || score!=0) throw runtime_error("wrong origin");
        cout<<"witness";
        for (int row:path) cout<<" "<<row;
        cout<<endl;
    }
    void run(int cap) {
        auto before=measure();
        for(int k=1;k<=cap;++k) {
            for(int t=0;t<10;++t) step(t);
            auto after=measure();
            int gain=dp[size_t(ref[9])*n+ref[8]];
            if(gain<0 || after<before) throw runtime_error("lost baseline");
            cout<<k<<" "<<after<<" "<<gain<<endl;
            // Prefixing a baseline period of gain zero makes every
            // score nondecreasing at period boundaries. Equal sums
            // therefore certify equality at every coordinate, not just
            // equality of a hash. For w<=14 the sum is below 2^36.
            if(gain>0) { recover(10*k,gain);return; }
            if(after==before) return;
            before=after;
        }
    }
};
int main() {
    int w,cap;
    if(!(cin>>w>>cap) || w<2 || w>14 || cap<1 || cap>10000) return 2;
    try { Strip s(w);s.run(cap); }
    catch(const exception &e) { cerr<<e.what()<<endl;return 1; }
}
