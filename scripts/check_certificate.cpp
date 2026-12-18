// Standalone Bellman *inequality* checker. Does not link to the optimizer.
// Usage: check_certificate file.txt [expected-side expected-score]
#include <algorithm>
#include <array>
#include <cstdint>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>

namespace {
using Word = std::uint32_t;
using Key = std::uint64_t;
int n;
void require(bool ok, const char* error) {
    if (!ok) throw std::runtime_error(error);
}
long long read(std::istream& in, long long a, long long b) {
    long long x;
    require(bool(in >> x) && a <= x && x <= b, "missing or out-of-range integer");
    return x;
}
int delta(Word e) { return int((e >> 24) ^ 128) - 128; }
Word child(Word e) { return e % 16777216; }

struct Layer {
    int root;
    std::vector<std::vector<std::array<Word,4>>> nodes;
    std::vector<std::vector<int>> tail;
    void load(std::istream& in, int k) {
        read(in,k,k);
        root = int(read(in,0,n*n));
        nodes.resize(n);
        tail.resize(n+1);
        tail[n] = {0,0};
        for (int j=0; j<n; ++j) {
            int count = int(read(in,1,j ? 16777215 : 1));
            nodes[j].resize(count+1);
            tail[j].resize(count+1);
            for (int p=1; p<=count; ++p) {
                for (Word& e : nodes[j][p]) e = Word(read(in,0,4294967295LL));
                Word zero = nodes[j][p][0];
                require(zero && !delta(zero), "missing zero continuation");
            }
        }
        for (int j=n-1; j>=0; --j)
            for (Word p=1; p<nodes[j].size(); ++p)
                for (int x=0; x<4; ++x) {
                    Word e = nodes[j][p][x];
                    if (!e) continue;
                    Word q = child(e);
                    require(q && q<tail[j+1].size(), "bad child");
                    // Maximum residual score paying just for the first row.
                    tail[j][p] = std::max(tail[j][p],delta(e)+(x%2)+tail[j+1][q]);
                }
    }
};

// A hit requires all components equal and a previous prefix at least
// as demanding. Collision eviction is allowed, false hits are not.
struct Visit {
    std::vector<Key> tag;
    std::vector<int> credit;
    Visit():tag(1u<<std::min(23,n+5)),credit(tag.size()) {}
    void clear() { std::fill(tag.begin(),tag.end(),0); }
    bool covered(int j, Word p, Word q, int context, int score) {
        Key key = (Key(j+1)<<52) + (Key(p)<<28) + (Key(q)<<4) + context;
        Key h = key * 0x9e3779b97f4a7c15ULL;
        h ^= h >> 29; h *= 0x94d049bb133111ebULL;
        auto i = (h ^ (h>>32)) & (tag.size()-1);
        if (tag[i]==key && credit[i]>=score) return true;
        tag[i]=key; credit[i]=score;
        return false;
    }
};

// Product traversal: for every admissible (a,b,c) check
// old(a,b)+|a| <= next(b,c). At the top, old is 0 and a is absent.
// The prefix is extendible by all zeros: a missing image or positive
// difference therefore already disproves the claimed upper certificate.
struct Transition {
    const Layer* old;
    const Layer& next;
    Visit& seen;
    void go(int j, Word p, Word q, int previous, int room, int diff) {
        require(q!=0 && diff<=0, "Bellman bound violated");
        if (j==n || seen.covered(j,p,q,4*previous+room,diff)) return;
        const int degree = (old?3:2) * (j==0 || j==n-1 ? 2 : 3) - 1;
        for (int x=0; x<4; ++x) {
            Word u = old ? old->nodes[j][p][x] : 1;
            if (!u || (!old && x%2)) continue;
            int a=x%2, b=x/2;
            for (int c=0; c<=1; ++c) {
                if (a+b+c > room) continue;
                int free = b ? degree/2 - previous - a - c : 3;
                if (free<0) continue;
                Word v=next.nodes[j][q][b+2*c];
                go(j+1,child(u),child(v),a+b+c,std::min(free,3),
                   diff + delta(u) + a - delta(v));
            }
        }
    }
};

struct Seam {
    const Layer &north, &south;
    Visit& seen;
    int target;
    void go(int j, Word p, Word q, int s) {
        require(s<=target,"seam exceeds bound");
        if (s+north.tail[j][p]+south.tail[j][q]<=target) return;
        if (seen.covered(j,p,q,0,s)) return;
        for (int x=0; x<4; ++x) {
            Word u=north.nodes[j][p][x], v=south.nodes[j][q][2*(x%2)+x/2];
            if (u && v) go(j+1,child(u),child(v),s+delta(u)+delta(v)+x%2+x/2);
        }
    }
};
void witness(std::istream& in, int score) {
    std::vector<int> row(n);
    for (int& x : row) x=int(read(in,0,(1<<n)-1));
    int total=0;
    for (int i=0;i<n*n;++i) if (row[i/n] & (1<<(i%n))) {
        ++total;
        int balance=0;
        for (int j=0;j<n*n;++j) if (j!=i && std::abs(i/n-j/n)<=1 && std::abs(i%n-j%n)<=1)
            balance += (row[j/n] & (1<<(j%n))) ? -1 : 1;
        require(balance>=0,"illegal cell");
    }
    require(total==score,"population mismatch");
}
}
int main(int argc,char** argv) try {
    require(argc==2 || argc==4,"usage: check_certificate FILE [SIDE SCORE]");
    std::ifstream in(argv[1]);
    n=int(read(in,2,24));
    int score=int(read(in,0,n*n));
    if (argc==4) require(std::to_string(n)==argv[2] && std::to_string(score)==argv[3],
                         "unexpected side or score");
    witness(in,score);
    Visit visits;
    Layer a,b;
    for (int k=1; k<=(n+1)/2; ++k) {
        b=Layer{};
        b.load(in,k);
        visits.clear();
        Transition{k>1 ? &a : nullptr,b,visits}.go(0,1,1,0,3,(k>1 ? a.root : 0)-b.root);
        std::swap(a,b);
        std::cout << "verified layer " << k << std::endl;
    }
    in >> std::ws;
    require(in.eof() && !in.bad(),"trailing data");
    const Layer& other = (n%2 ? b : a);
    visits.clear();
    Seam{a,other,visits,score}.go(0,1,1,a.root+other.root);
    std::cout << "certified P(" << n << ")=" << score << std::endl;
    return 0;
} catch (const std::exception& e) {
    std::cerr << "REJECT: " << e.what() << '\n';
    return 1;
}
