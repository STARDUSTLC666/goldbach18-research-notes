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
 "1RI1RA_0LC1RB_---0LF_1RM1LO_1LK1RE_0LG1LF_1LG1LH_0RA1RJ_0RD0RL_"
 "0RE0RJ_0RB0LF_1RB1RL_0LO0RL_0LQ1RN_1RN0LQ_0LD1LP_0RI0LP";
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
 assert(p>=5 && prime(p) && q>=4 && a>0);
 Tape t(entry(p,d,word));
 t.run(cost(p,d),gate(p,0,word));
 auto j=entry(q,q-1,"");
 j.left=ones(p)+"0"+j.left;
 t.run(q+1,j);
 Expected g=gate(q,a,"");
 g.left=ones(p)+"0"+g.left;
 t.run(cost(q,q-1),g);
 string next=payload(0,q);
 t.run(2*p+q+a+10,entry(p-2,p-3,next));
 auto moved=t.steps;
 int b=mark(p-2,p-3);
 t.run(cost(p-2,p-3),gate(p-2,b,next));
 if(verbose) cout<<p<<"+"<<q<<" -> "<<p-2<<"+"<<q+2<<" at "<<moved;
 if(prime(p-2)) {
   auto x=entry(q+2,q+1,"");
   x.left=ones(p-2)+"0"+x.left;
   t.run(q+3,x);
   auto y=gate(q+2,mark(q+2,q+1),"");
   y.left=ones(p-2)+"0"+y.left;
   t.run(cost(q+2,q+1),y);
   if(verbose) cout<<" -> right divisor "<<mark(q+2,q+1)+1<<" of "<<q+2<<" at "<<t.steps<<"\n";
 } else {
   t.run(2*(p-2)+b+12,entry(p-1,p-2,next));
   int c=mark(p-1,p-2);
   assert(c>0);
   if(verbose) cout<<" -> "<<p-1<<"+"<<q+2<<" at "<<t.steps;
   t.run(cost(p-1,p-2),gate(p-1,c,next));
   t.run(2*(p-1)+c+12,entry(p,p-1,next));
   if(verbose) cout<<" -> "<<p<<"+"<<q+2<<" at "<<t.steps<<"\n";
 }
}
int main() {
 assert(raw.size()==118);
 Tape z({'G',"100000000","0000111"});
 z.run(96,entry(9,8,payload(0,4)));
 cout<<"Four-mark seed reached 9+6 at "<<z.steps<<"\n";
 for(int q=6;q<=20;q+=2) {
   for(int n:{9,10}) {
     int a=mark(n,n-1);
     z.run(cost(n,n-1),gate(n,a,payload(0,q-2)));
     z.run(2*n+a+12,entry(n+1,n,payload(0,q-2)));
   }
   cout<<"Seed reached 11+"<<q<<" at "<<z.steps<<"\n";
   int b=mark(q,q-1);
   z.run(cost(11,10)+(q+1)+cost(q,q-1)+(2*11+q+b+10),entry(9,8,payload(0,q)));
 }
 int cases=0;
 for(int n=2;n<=45;++n) for(int d=1;d<n;++d) {
   Tape t(entry(n,d,"10100111"));
   t.run(cost(n,d),gate(n,mark(n,d),"10100111"));
   ++cases;
 }
 cout<<"Verified capped divisor tests: "<<cases<<"\n";
 cases=0;
 for(int p=5;p<=31;++p) if(prime(p))
   for(int q=4;q<=40;++q) if(!prime(q))
     for(int u=0;u<=q-2;++u) { checkRight(p,q,u,false);++cases; }
 cout<<"Verified full-cap right returns: "<<cases<<"\n";
 checkRight(89,9,7,true);
 checkRight(19,15,0,true);
 checkRight(31,25,13,true);
 assert(98==79+19 && prime(79) && prime(19));
}
