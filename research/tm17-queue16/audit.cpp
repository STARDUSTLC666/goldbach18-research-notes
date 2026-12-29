// Independent absolute-coordinate replay.  C++17, no external libraries.
// Inputs are finite queues with the five marker positions of each block.
// The checks concern these finite runs only.  See the Lean files for proofs.
#include <algorithm>
#include <array>
#include <cstdlib>
#include <fstream>
#include <iostream>
#include <stdexcept>
#include <string>
#include <vector>
using namespace std;
using U = unsigned long long;
static void need(bool x, const string& why) {
    if (!x) throw runtime_error(why);
}
int swapAI(int s) { return s==0 ? 8 : s==8 ? 0 : s; }
struct Op { int ink, delta, next; };
array<array<Op,2>,16> normalized;
array<array<bool,2>,16> seen{};
void readMachine() {
    string word;
    ifstream f("table.txt");
    need(bool(f>>word) && word.size()==16*7-1, "table size");
    for (int s=0;s<16;++s) for (int b=0;b<2;++b) {
        string a=word.substr(7*s+3*b,3);
        if(a=="---") {
            need(s==4 && b==1, "unexpected halt");
            normalized[swapAI(s)][b]={0,0,-1};
        } else {
            need((a[0]=='0'||a[0]=='1') && (a[1]=='L'||a[1]=='R') &&
                a[2]>='A' && a[2]<='P', "malformed action");
            normalized[swapAI(s)][b]={a[0]-'0',a[1]=='R'?1:-1,swapAI(a[2]-'A')};
        }
    }
}
bool prime(int x) {
    if(x<2)return false;
    for(int d=2;d*d<=x;++d)if(x%d==0)return false;
    return true;
}
struct Replay {
    int h=0, s=0;
    U t=0;
    vector<int> tape;
    int at(int j)const {
        need(j>=-8 && j+8<(int)tape.size(),"head outside allocated region");
        return tape[j+8];
    }
    bool tick() {
        int b=at(h);
        seen[s][b]=true;
        Op z=normalized[s][b];
        if(z.next<0)return false;
        tape[h+8]=z.ink;
        h+=z.delta;
        s=z.next;
        need(++t<1000000000ULL,"audit budget");
        return true;
    }
    bool candidate(int base,int p,int n)const {
        if(s!=1 || h!=base+p+2)return false;
        for(int j=0;j<n+5;++j)
            if(at(base+j)!=(j==1 || j==2 || (p+3<=j && j<=n+3)))return false;
        return true;
    }
    void check(const vector<int>& batch, bool report98) {
        int size=0;
        for(int n:batch)size+=n+5;
        tape.assign(size+200,0);
        int base=0;
        for(int n:batch) {
            need(n>=4,"row below four");
            for(int j:{1,n-1,n+1,n+2,n+3})tape[base+8+j]=1;
            base+=n+5;
        }
        need(count(tape.begin(),tape.end(),1)==int(5*batch.size()),"framing");
        base=0;
        U trials=0, left=0, right=0;
        for(int n:batch) {
            auto initial=tape;
            U begin=t;
            need(s==0 && base==h,"entry");
            for(int i=0;i<n;++i)need(tick(),"early halt in loader");
            int p=n-2;
            for(;;) {
                need(candidate(base,p,n),"missing candidate");
                ++trials;
                int q=n-p;
                if(report98 && n==98)
                    cout<<"98 ("<<p<<","<<q<<") relative="<<t-begin<<"\n";
                if(p==1) {
                    need(tick() && !tick(),"halt on exhaustion");
                    need(h==base+2 && s==4,"head at E1");
                    need(at(h)==1 && at(h+1)==0 && at(h+n+2)==0,"output guards");
                    for(int i=2;i<n+2;++i)need(at(h+i)==1,"unary failed target");
                    for(int j=2;j<=n-2;++j)need(!(prime(j)&&prime(n-j)),"missed pair");
                    need(equal(initial.begin(),initial.begin()+base+8,tape.begin()),"prior blocks");
                    need(equal(initial.begin()+base+n+5+8,initial.end(),tape.begin()+base+n+5+8),
                         "later blocks");
                    need(t==2072 && n==11,"expected negative test");
                    cout<<"stopped target="<<n<<" t="<<t<<" head="<<h<<" state=E1\n";
                    return;
                }
                bool done=prime(p)&&prime(q);
                if(!done) {
                    if(prime(p))++right;else ++left;
                }
                do {
                    need(tick(),"early halt");
                    need(base-1<=h && h<=base+n+5,"frame boundary");
                } while(done ? !(s==0 && h==base+n+5) : !candidate(base,p-1,n));
                if(done)break;
                --p;
            }
            for(int j=0;j<n+5;++j)
                need(at(base+j)==(j!=0 && j!=p+2 && j!=n+4),"ledger");
            need(equal(initial.begin(),initial.begin()+base+8,tape.begin()),"earlier ledger");
            need(equal(initial.begin()+base+n+5+8,initial.end(),tape.begin()+base+n+5+8),
                "future frames");
            base+=n+5;
            if(report98 && n==98)
                cout<<"98 accepted relative="<<t-begin<<"\n";
        }
        cout<<"accepted rows="<<batch.size()<<" t="<<t<<" width="<<base
            <<" pairs="<<trials<<" left composite="<<left<<" right composite="<<right<<"\n";
        need(tick(),"drift entry");
        for(int i=0;i<64;++i)need(s==8 && at(h)==0 && tick(),"drift");
    }
};
int main() {
    readMachine();
    vector<int> a;
    for(int i=4;i<=98;i+=2)a.push_back(i);
    Replay{}.check(a,true);
    Replay{}.check({4,6,11,8},false);
    int total=0;
    for(auto row:seen)for(bool b:row)total+=b;
    cout<<"distinct state-symbol pairs in both runs="<<total<<"/32\n";
    need(total==32,"coverage");
}
