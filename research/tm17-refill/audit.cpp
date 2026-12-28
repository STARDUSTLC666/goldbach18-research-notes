// Finite tape checks at absolute coordinates, independent of the Lean proofs.
#include <array>
#include <cassert>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
const string label="1RK1RA_0LE0RB_0LJ1LC_0RO1LC_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RQ_1RD1RN_1RF0RL_0LG1RB_0RB0RN_???1RK_1LB0RP_1LP1RP";

struct Action { int bit,dir,state; };
struct Tape {
    array<int,4096> u{};
    array<Action,34> a;
    int pos=2048, state=0, pop=0;
    long long ticks=0;
    Tape(string choice) {
        string s=label;
        s.replace(14*7,3,choice);
        for (int k=0;k<34;k++) {
            string v=s.substr(k/2*7+3*(k%2),3);
            a[k]={v[0]-'0',v[1]=='R'?1:-1,v[2]-'A'};
        }
    }
    void set(int offset) { int i=pos+offset; pop+=1-u.at(i); u.at(i)=1; }
    void step() {
        Action x=a[2*state+u.at(pos)];
        assert(x.state >=0 && x.state<17);
        pop+=x.bit-u[pos]; u[pos]=x.bit; state=x.state; pos+=x.dir;
        ++ticks;
    }
    bool entry(int p,int q) const {
        if (state!=1 || pop!=2+q || u.at(pos)!=0 ||
            u.at(pos-p)!=1 || u.at(pos-p-1)!=1) return false;
        for(int j=1;j<=q;j++) if(!u.at(pos+j))return false;
        return true;
    }
};

void refill(string choice,int c,int p,int q) {
    Tape x(choice);
    x.state=3;
    for (int i=1;i<=q+1;i++) x.set(-i);
    for (int i=1;i<=p+1;i++) x.set(-q-2-i);
    int cost=5+3*q+12+c;
    for(int i=0;i<q-2;i++)cost+=i%2 ? 2*(i+2)+9 : 2*(i+1)+7;
    while(x.ticks<cost)x.step();
    assert(x.state==1 && x.pop==p+2 && x.u.at(x.pos)==0);
    assert(x.u.at(x.pos+1) && x.u.at(x.pos+2));
    for(int i=1;i<=p;i++) assert(x.u.at(x.pos-q-3-i));
    while(!x.entry(p+q+1,3) && x.ticks<10000000) x.step();
    assert(x.entry(p+q+1,3));
}

int main(){
    for(int p=3;p<=25;p+=2)for(int q=3;q<=25;q+=2){
        refill("1LQ",7,p,q);
        refill("1LC",9,p,q);
    }
    cout<<"288 staged refills checked (odd p,q from 3 through 25)\n";
    Tape x("1LL");
    cout<<"O0 = 1LL from blank state A\nticks p q sum\n";
    vector<pair<int,int>> checkpoints={{26,2},{23,5},{34,2},{31,5},{50,2},{47,5},
        {74,2},{73,3},{90,2},{89,3},{98,2},{97,3},{114,2},{113,3},{122,2},
        {113,11},{146,2},{139,9},{164,2}};
    vector<int> seen;
    bool at148=false;
    for(auto [p,q]:checkpoints){
        while(!x.entry(p,q) && x.ticks<3000000000LL) {
            if(x.state==1 && x.pop>=4 && x.pop<=147 && at148){
                int j=x.pop-2;
                if(x.entry(148-j,j)) seen.push_back(j);
            }
            x.step();
        }
        assert(x.entry(p,q));
        if(p==26)assert(x.ticks==5571);
        if(p==146 && q==2)at148=true;
        cout<<x.ticks<<' '<<p<<' '<<q<<' '<<p+q<<'\n';
    }
    cout<<"Canonical right operands on row 148 from its start to row 166:";
    for(int n:seen)cout<<' '<<n;
    cout<<'\n';
    assert((seen==vector<int>{2,3,4,5,6,7,8,9}));
}

