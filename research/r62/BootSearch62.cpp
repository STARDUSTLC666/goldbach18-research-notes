// Adapted from R57 BootSearch57 by changing the table, search mask and patch radius.
// Bounded search near the 18-state joint sieve, C++17.
// The first two modes require exact restoration within the input and its
// two delimiting zeros. Instruction order for each row is 0,1.
// Usage: g++ -O3 -std=c++17 BootSearch62.cpp -o /tmp/search62
//        /tmp/search62 self
//        /tmp/search62 parity
//        /tmp/search62 patch
//        /tmp/search62 joint
#include <cstdint>
#include <iostream>
#include <iterator>
#include <sstream>
#include <string>
using namespace std;
using U = uint64_t;
constexpr int G=6, K=10, L=11, N=13, O=14, P=15;
int order[] = {3,4,5,6,7,9,25,11,8,13,14,23,10,12,15,16,17,18,19,20,21,22,24};
U nodes=0, hits=0;
int row[36];
bool parity;
int encode(const string& a) {
  return a[0]=='-' ? -1 : 4*(a[2]-'A')+(a[0]=='1')+2*(a[1]=='R');
}
string show(int x) {
  return x<0 ? "---" : string{char('0'+(x&1)),char(x&2?'R':'L'),char('A'+(x>>2))};
}
bool prime(int n) {
  for(int i=2;i*i<=n;i++) if(n%i==0) return false;
  return true;
}
// The input occupies positions 1,...,n+1. Its delimiters are 0 and n+2.
U initial(int n) { return (2ULL<<(n+1))-2; }
struct Run {
  int h=4,s=G;
  U tape;
  int left;
  explicit Run(int n):tape(initial(n)),left(6*n+25){}
  int addr() const { return 2*s+int((tape>>h)&1); }
  void step(int x) {
    tape=(tape&~(1ULL<<h))|(U(x&1)<<h);
    h+=(x&2)-1; s=x>>2; left--;
  }
};
void visit(int i,Run r,U unassigned,int changes,int fresh) {
  nodes++;
  for(;;) {
    int n=order[i];
    while(r.h>=0 && r.h<=n+2 && r.left) {
      int j=r.addr(), x=row[j];
      if(changes && (unassigned>>j&1)) {
        unassigned&=~(1ULL<<j);
        for(int z=0;z<72;z++) {
          // In parity mode L,M,N can be named by order of first use.
          if(parity && z/4>fresh && z/4<=N) continue;
          if(!parity && z==x) continue;
          if(r.h==0 && !(z&2) && (z!=4*P || prime(n))) continue;
          if(r.h==n+2 && z&2 && (z!=4*O+2 || !prime(n))) continue;
          row[j]=z;
          auto t=r; t.step(z);
          visit(i,t,unassigned,changes-1,fresh+(z/4==fresh && fresh<=N));
        }
        row[j]=x;
        if(parity) return;
      }
      if(x<0) return;
      r.step(x);
    }
    if((prime(n)? r.h!=n+3 || r.s!=O : r.h!=-1 || r.s!=P) || r.tape!=initial(n)) return;
    if(++i==int(size(order))) {
      hits++;
      if(hits<=10) {for(int z:row) cout<<show(z)<<" "; cout<<endl;}
      return;
    }
    r=Run(order[i]);
  }
}
// Real second-block entry of C(2,n) after the fixed G0 success.
// The physical origin is at bit 15. A tape translation is harmless.
U block(int n) {return 7ULL | (initial(n)<<3);}
Run real(int n) {
  Run a(n); a.tape=block(n)<<15; a.h=22; a.left=6*n+35; return a;
}
bool goal(const Run& r,int n,bool yes) {
  const int len=n+5;
  if(!yes) return r.h+1+len<=64 && r.tape==(block(n)<<(r.h+1));
  if(r.h<len+1)return false;
  int start=r.h-len-1;
  U mask=((1ULL<<len)-1)<<start;
  U gap=mask^r.tape;
  return gap && !(gap&(gap-1)) && gap>(1ULL<<start) && gap<(1ULL<<(start+len-1));
}
void joint(int i,Run r,U unassigned,int changes) {
  nodes++;
  for(;;){
    int n=order[i]; bool yes=prime(n);
    while(true) {
      if(r.h<0||r.h>=64)return;
      if(r.s==O && goal(r,n,yes))break;
      if(!r.left)return;
      int j=r.addr(),x=row[j];
      if(changes && (unassigned>>j&1)) {
        unassigned&=~(1ULL<<j);
        for(int z=0;z<72;z++)if(z!=x){
          row[j]=z;auto t=r;t.step(z);
          joint(i,t,unassigned,changes-1);
        }
        row[j]=x;
      }
      if(x<0)return;
      r.step(x);
    }
    if(++i==int(size(order))){
      hits++;
      if(hits<=10){ for(int z:row)cout<<show(z)<<" "; cout<<endl; }
      return;
    }
    r=real(order[i]);
  }
}
int main(int argc,char** argv) {
  if(argc!=2 || (string(argv[1])!="patch" && string(argv[1])!="parity" && string(argv[1])!="joint" && string(argv[1])!="self")) return 2;
  parity=string(argv[1])=="parity";
  stringstream t("1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO "
                 "0LI 0RH 0LK 0RG 1LI 1RP 1LP 1LJ 1LL 1RN 1LM 1RI "
                 "1LK 1RN 0RO 1RN 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB");
  for(auto& x:row) {string s; t>>s; x=encode(s);}
  if(string(argv[1])=="self") {
    // Control. Remove 25 by substituting 23 and test the unmodified table.
    for(int& z:order) if(z==25) z=23;
    visit(0,Run(3),0,0,L);
    if(hits!=1) return 3;
    joint(0,real(3),0,0);
    if(hits!=2) return 4;
    cout<<"self PASS"<<endl;
    return 0;
  }
  U mask=255ULL<<(2*K);
  if(!parity) mask|=257ULL|(30ULL<<(2*G));
  if(string(argv[1])=="joint") joint(0,real(3),mask,4);
  else visit(0,Run(3),mask,parity?8:5,L);
  cout<<argv[1]<<" nodes="<<nodes<<" hits="<<hits<<endl;
}
