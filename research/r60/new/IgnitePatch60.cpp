// Finite search for a 1-entry repair of the fixed 17-state board.
// Cells 0..63, initial head 24. Stop at the first out-of-bounds move.
#include <cstdio>
#include <cstdint>
using U=uint64_t;
static int table[36];
constexpr int O=14;
constexpr U bit=U(1)<<24;
U pairBits(int p,int q){
 return ((U(1)<<(p+1))-1)|(((U(1)<<(q+1))-1)<<(p+2));
}
bool path(U b,int s,U goal,int z,int steps){
 int x=24;
 for(int i=1;i<=steps;i++){
  int a=table[s*2+((b>>x)&1)];
  if(a<0)return false;
  b=(b&~(U(1)<<x))|(U(a&1)<<x);
  x+=(a&2)?1:-1;
  if(x<0||x>=64)return false;
  s=a/4;
  if(s==z&&((goal<<x)>>x)==goal&&b==(goal<<x))return true;
 }
 return false;
}
bool unit(){
 int x=24,s=O;
 U b=pairBits(1,2)*bit;
 for(int i=1;i<=64;i++){
  int a=table[s*2+((b>>x)&1)];
  if(a<0)return false;
  b=(b&~(U(1)<<x))|(U(a&1)<<x);
  x+=(a&2)?1:-1;
  if(x<0||x>=64)return false;
  s=a/4;
  if(s==0&&x>0&&x<=60&&b==(29ULL<<(x-1)))return true;
 }
 return false;
}
unsigned pass[4];
void test(){
 pass[0]++;
 if(!unit())return;
 pass[1]++;
 if(!path(pairBits(2,2)*bit,O,pairBits(4,2),O,128))return;
 pass[2]++;
 for(int i=0;i<18;i++)if(path(0,i,pairBits(2,2),O,128)){
  pass[3]++;
  printf("start=%d",i);
  for(int a:table)printf(" %d",a);
  puts("");return;
 }
}
int main(){
 const char*m="---1RB0LF1RG0LP1LC0LF0RQ0RO0LJ1LQ0LD0RO0RH0LK1RI0LJ1RH1LP1LJ1RP1LL1RN1LM1RN1LK0RO1RN0RD1RA0RO1LC1LE1RQ";
 for(int i=0;i<34;i++,m+=3)table[i]=*m=='-'?-1:(m[2]-'A')*4+(m[1]=='R')*2+(*m-'0');
 // A0 is fixed by the halt requirement. Redirect one of the other 33
 // entries to R. Its direction and written bit are arbitrary.
 for(int i=1;i<34;i++){
  int old=table[i];
  for(table[i]=68;table[i]<72;table[i]++)
   for(table[34]=-1;table[34]<72;table[34]++)
    for(table[35]=-1;table[35]<72;table[35]++)test();
  table[i]=old;
 }
 printf("boards=%u unit=%u growth=%u boot=%u\n",pass[0],pass[1],pass[2],pass[3]);
}
