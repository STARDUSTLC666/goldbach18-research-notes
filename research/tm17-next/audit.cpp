// Independent finite audit in absolute coordinates. Build without NDEBUG.
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <regex>
#include <string>
#include <utility>
#ifdef NDEBUG
#error "Compile with assertions enabled."
#endif
using namespace std;
struct Action { int bit, dir, state; };
array<Action,34> board;
void load() {
    ifstream f("table.txt"), src("src/NextCore.lean");
    string table, body((istreambuf_iterator<char>(src)), istreambuf_iterator<char>());
    f>>table;
    body.resize(body.find("def code :"));
    regex a(R"(some \((true|false),(true|false),([0-9]+)\))");
    smatch m; int j=0;
    while (regex_search(body,m,a)) {
        int b=m[1]=="true", d=m[2]=="true", k=stoi(m[3].str());
        assert(k>=0 && k<17 && j<34);
        assert(table.substr(7*(j/2)+3*(j%2),3)==string(1,'0'+b)+(d?'R':'L')+char('A'+k));
        board[j++]={b,2*d-1,k};
        body=m.suffix().str();
    }
    assert(j==34 && table.size()==118);
}
constexpr int Z=384;
struct TM {
    array<int,2*Z> tape{};
    array<bool,34> used{};
    int h=0, s=0;
    long long t=0;
    int &cell(int i) { assert(-Z<i && i<Z);return tape[i+Z]; }
    void step(int n) {
        assert(n>=0);
        t+=n;
        while (n-->0) {
            const int i=2*s+cell(h);
            used[i]=true;
            const auto &a=board[i];
            cell(h)=a.bit;
            s=a.state;
            h+=a.dir;
        }
    }
    void check(int p,int q) {
        assert(s==12);
        for(int i=1-Z;i<Z;i++) {
            int j=i-h-1;
            assert(cell(i)==int(j==-p-1 || (-p+1<=j && j<0) || (0<j && j<=q+1)));
        }
    }
    bool same(const TM &x) const {return h==x.h && s==x.s && tape==x.tape;}
};
pair<int,int> divide(int n,int d) {
    int cost=0;
    for(;d>0;--d) {
        int t=n-1-d;
        cost+=d+3;
        for(int i=0;i<t;++i)
            cost+=(i%d==d-1) ? 2*(i+d)+9 : 2*(i+d-1-i%d)+7;
        if(n%d==0)return {d-1,cost+t+4};
        cost+=n+2;
    }
    assert(false);
    return {};
}

void lane(bool single,int last) {
    TM x;
    x.s=14;
    int n=single?26:8;
    if(single)x.cell(-27)=1;
    else x.cell(-5)=x.cell(-8)=1;
    x.step(single?20622:211);
    int lc=0,rc=0,rows=0;
    for(;n<=last;n+=2) {
        int p=n-3,q=3;
        x.check(p,q);
        if(n==8 || n==26 || n==98)cout<<"Entry "<<n<<" at "<<x.t<<", head "<<x.h<<'\n';
        while(true) {
            x.check(p,q);
            if(n==98)cout<<"Check "<<p<<"+"<<q<<" at "<<x.t<<'\n';
            auto [a,i]=divide(p,p-1);
            auto [c,j]=divide(q,q-1);
            if(a) { x.step(i+2*p-a+7);++lc; }
            else if(c) { x.step(i+j+2*q-c+2*p+17);++rc; }
            else {
                auto [v,k]=divide(n,q-1);
                assert(v>0);
                x.step(i+j+k+q+2*n-v+17);
                x.check(n-1,3);
                ++rows;
                if(n==98)cout<<"Entry 100 at "<<x.t<<'\n';
                break;
            }
            --p; ++q;
            assert(p>=2);
        }
    }
    int used=0;for(bool z:x.used)used+=z;
    cout<<"Start from row "<<(single?26:8)<<", reached "<<n<<" at "<<x.t<<", rows "<<rows
        <<", left rejects "<<lc<<", right rejects "<<rc<<", actions used "<<used<<'\n';
    assert(used==34);
}
void edge() {
    int count=0;
    for(int q=4;q<=92;++q) {
        auto [v,k]=divide(q,q-1);
        if(!v)continue;
        TM x;
        x.cell(-3)=x.cell(-1)=1; x.s=12;x.h=-1;
        for(int j=1;j<=q+1;++j)x.cell(j)=1;
        x.check(2,q);
        x.step(divide(2,1).second+k+2*q-v+4+17);
        assert(x.s==12);
        x.check(1,q+1);
        TM orig=x;
        x.step(1);assert(!orig.same(x) && x.s==1);
        x.step(1);assert(orig.same(x));++count;
    }
    cout<<"Local exhaustion checks from (2,q) with composite q: "<<count<<'\n';
    TM x;x.s=14;x.step(200);assert(x.h==-200 && x.s==14);
    for(int i=1-Z;i<Z;i++)assert(x.cell(i)==int(-200<i&&i<=0));
    cout<<"Blank O wrote 200 consecutive marks moving left\n";
}
int main() {
    load();edge();
    cout<<"Single mark at -27\n";
    lane(true,152);
    cout<<"Two marks at -8 and -5\n";
    lane(false,152);
}
