// Independent absolute-coordinate simulation of the 17-state table.
// Compile without -DNDEBUG: all tape and phase comparisons are assertions.
#include <array>
#include <cassert>
#include <iostream>
#include <string>
using namespace std;
#ifdef NDEBUG
#error "Enable assertions for the audit"
#endif
using Count = long long;
const string raw =
 "1RI1RA_0LC1RB_---0LF_1RM0LN_1LK1RE_0LG1LF_1LG1LH_0RA1RJ_0RD0RL_"
 "0RE0RJ_0RB0LF_1RB1RL_0LO0RL_1RN0LP_1RH1LB_0LQ1LP_0RD1LD";
string ones(int n) { assert(n>=0); return string(n,'1'); }
string payload(int u,int v) { return ones(u+1)+"0"+ones(v)+"0"; }
struct Expected { char state; string left,right; };
Expected entry(int n,int d,string tail) {
 return {'B',ones(n-d)+"0"+ones(d),"0"+tail};
}
Expected gate(int n,int a,string tail) {
 return {'D',ones(n-a)+"0",ones(a)+"0"+tail};
}
struct Tape {
 array<char,2048> bit;
 int head=1024;
 char state;
 Count steps=0;
 explicit Tape(const Expected& x) : state(x.state) {
    bit.fill('0');
    string text=x.left+x.right;
    for(int i=0;i<int(text.size());++i) bit.at(head-int(x.left.size())+i)=text[i];
 }
 void run(Count ticks, const Expected& target) {
    for(Count i=0;i<ticks;++i) {
       char& cell=bit.at(head);
       int idx=7*(state-'A')+3*(cell-'0');
       assert(raw.at(idx)!='-');
       cell=raw[idx]; head+=raw[idx+1]=='R'?1:-1; state=raw[idx+2];steps++;
    }
    assert(state==target.state);
    Tape want(target);
    for(int i=0;i<int(bit.size());++i) {
       int j=i-head+want.head;
       assert(bit[i]==(j>=0&&j<int(bit.size())?want.bit[j]:'0'));
    }
    assert(abs(head-want.head)<512);
 }
};
int mark(int n,int cap) {
 while(n%cap!=0) --cap;
 return cap-1;
}
Count cost(int n,int cap) {
 Count z=0;
 for(int d=cap;d>=1;--d) {
   int t=n-d-1;
   z+=d+3;
   for(int i=0;i<t;++i) {
     int b=d-1-i%d;
     z+=b==0?2*(i+d)+9:2*(i+b)+7;
   }
   if(n%d==0) return z+t+4;
   z+=n+2;
 }
 assert(false);return 0;
}
bool prime(int n) { return n>=2 && mark(n,n-1)==0; }
void checkRight(int p,int q,int u,bool verbose) {
 int d=p-1,v=q-u-2;
 auto word=payload(u,v);
 int a=mark(q,q-1);
 assert(p>=7 && prime(p) && q>=9 && q%2 && a>=2);
 Tape t(entry(p,d,word));
 t.run(cost(p,d),gate(p,0,word));
 auto j=entry(q,q-1,"");
 j.left=ones(p)+"0"+j.left;
 t.run(q+1,j);
 Expected g=gate(q,a,"");
 g.left=ones(p)+"0"+g.left;
 t.run(cost(q,q-1),g);
 string next=payload(0,q-a+2)+ones(a-2);
 t.run(2*p+q-a+8,entry(p-2,p-3,next));
 auto moved=t.steps;
 if(prime(p-2)&&q==9) {
   Count gain=cost(p-2,p-3)+(q+3)+cost(q+2,q+1)+3;
   t.run(gain,entry(p+q,q+2,"1"));
   if(verbose) cout<<p<<"+"<<q<<" -> "<<p-2<<"+"<<q+2<<" at "<<moved
     <<" -> "<<p+q<<"+2 at "<<t.steps<<"\n";
 } else {
   int b=mark(p-2,p-3);
   t.run(cost(p-2,p-3),gate(p-2,b,next));
   if(verbose) cout<<p<<"+"<<q<<" returned at "<<moved<<", divisor "<<b+1<<" of "<<p-2<<" at "<<t.steps<<"\n";
 }
}
int main() {
 assert(raw.size()==118);
 Tape z({'O',"",""});
 z.run(7,entry(2,1,payload(0,0)));
 z.run(22,entry(4,2,payload(0,0)));
 z.run(19,gate(4,1,payload(0,0)));
 z.run(21,entry(7,6,""));
 z.run(318,{'G',"","00111111001"});
 cout<<"Blank steps verified through "<<z.steps<<"\n";
 int cases=0;
 for(int n=2;n<=45;++n) for(int d=1;d<n;++d) {
   Tape t(entry(n,d,"10100111"));
   t.run(cost(n,d),gate(n,mark(n,d),"10100111"));
   ++cases;
 }
 cout<<"Verified capped divisor tests: "<<cases<<"\n";
 cases=0;
 for(int p=7;p<=31;++p) if(prime(p))
   for(int q=9;q<40;q+=2) if(!prime(q))
     for(int u=0;u<=q-2;++u) { checkRight(p,q,u,false);++cases; }
 cout<<"Verified full-cap right returns: "<<cases<<"\n";
 for(int p:{139,211}) {
    for(int i=2;i<9;++i) assert(!prime(p+9-i));
    checkRight(p,9,7,true);
 }
 assert(209==11*19 && prime(197) && prime(23) && 197+23==220);
}
