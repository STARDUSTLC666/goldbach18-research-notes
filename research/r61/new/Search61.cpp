// Two prescribed zero-branch repairs. A cap miss is never an impossibility proof.
#include <cstdio>
#include <cassert>
#include <cstring>

#include <utility>
#include <cstdint>
using U=__uint128_t;
constexpr int O=14;
constexpr U bit=1;
static int T[36];
constexpr int limit=512;
const char *old="---1RB0RR1RG0LP1LC0LF0RQ0RO0LJ1LQ0LD0RO0RH0LK1RI0LJ1RH1LP1LJ1RP1LL1RN1LM1RN1LK0RO1RN0RD1RA0RO1LC1LE1RQ1RK1LD";
int decode(const char*x){return *x=='-'?-1:4*(x[2]-'A')+2*(x[1]=='R')+x[0]-'0';}
int mv(int b, int r, char to){return 4*(to-'A')+2*r+b;}
void base(int i){
 for(int j=0;j<36;j++)T[j]=decode(old+3*j);
 if(i>0){// two R0-free repairs of the same 17-state board
  T[2]=mv(0,0,'F');T[8]=mv(1,0,'H');T[11]=mv(i==1,0,'R');
  T[35]=mv(0,1,i==1?'O':'J');
 }
}
U pairTape(int p,int q){return ((bit<<(p+1))-1) | (((bit<<(q+1))-1)<<(p+2));}

static unsigned long long touched;
// The least significant bit of r lies under the head. The stacks
// grow into blank space. Stop before losing a nonzero high bit.
int run(int p,int q,bool merge){
 touched=0;
 U l=0,r=pairTape(p,q);int i=O;
 U goal=merge?pairTape(p+q,2):pairTape(p-1,q+1);
 for(int j=1;j<=limit;j++){
  int slot=2*i+(r&1);touched|=1ULL<<slot;int a=T[slot];
  if(a<0)break;
  i=a/4;
  if(a&2){if(l>>127)break;l=2*l+(a&1);r>>=1;}
  else{if(r>>127)break;r=2*((r&~bit)+(a&1))+(l&1);l>>=1;}
  if(i==O&&!l&&r==goal)return j;
 }
 return 0;
}
constexpr std::pair<int,int> samples[]={{2,2},{2,3},{3,2},{2,5},{2,7},{2,11},{2,13}};
void scan(int i,int a,int b){
 long hist[10]={};int saved_a=T[a],saved_b=T[b],saved_r=T[34];
 for(int r0=i?-1:saved_r;r0<=(i?71:saved_r);r0++){
  T[34]=r0;
  for(int x=-1;x<72;x++)for(int y=-1;y<72;y++){
   T[a]=x;T[b]=y;++hist[0];
   int n=0;
   for(auto [p,q]:samples){
    if(!run(p,q,true))break;
    ++hist[++n];
   }
   if(n!=7)continue;
   if(run(2,25,false))++hist[8];
   int t=run(2,25,true);
   if(t){
    ++hist[9];
    printf("merge %d %d %d %d %d %d %d",i,a,b,r0,x,y,t);
    for(int h=0;h<36;h++)printf(" %d",(touched>>h)&1?T[h]:-1);
    puts("");
   }
  }
 }
 T[34]=saved_r;T[a]=saved_a;T[b]=saved_b;
 printf("base=%d slots=%c0,%c0",i,65+a/2,65+b/2);
 for(int j=0;j<=9;j++)printf(" %ld",hist[j]);
 puts("");
}
int main(){
 assert(std::strlen(old)==108);
 for(int i=0;i<3;i++){
  base(i);
  assert(run(2,2,true) && run(2,13,true) && run(2,25,true));
  scan(i,12,20);scan(i,22,24);
 }
}
