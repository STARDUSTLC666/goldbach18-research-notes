// Independent two-nonhalt edit check for total tables, with one deletion
// superimposed after the traces have been evaluated.
#include <array>
#include <iostream>
#include <cstdint>
#include <string>
#include <cassert>
#include <algorithm>
using namespace std;
using U=uint64_t;
constexpr U bit(unsigned n){return U(1)<<n;}
struct State{U cells;int x,s;};
struct Move{int bit,d,s;bool operator==(Move q)const{return bit==q.bit&&d==q.d&&s==q.s;}};
using Table=array<Move,34>;
Table table;
struct Row{int p,q,r,s,n;};
constexpr Row rows[]={{1,11,0,0,512},{1,19,0,0,512},{3,3,5,3,512},{4,4,3,5,512},{3,9,1,11,1024},{5,3,7,3,1024},{7,9,5,11,2048},{9,3,8,4,2048},{7,5,11,3,2048}};
State goal(int p,int q){
 U m=bit(24);for(int i=2;i<=p;i++)m|=bit(24+i);
 for(int i=2;i<q+2;i++)m|=bit(24+p+i);
 return {m,24+p,12};
}
bool check(U overwritten){
 U open=(bit(34)-1)^overwritten;
 for(auto z:rows){
  if(!z.r&&!(overwritten&(bit(24)|bit(2)))){open&=(bit(24)|bit(2));continue;}
  State x=goal(z.p,z.q),y=goal(z.r,z.s);
  U seen=0;
  for(int i=0;i<=z.n;i++){
   if(z.r&&x.x==y.x&&x.cells==y.cells&&x.s==12)break;
   if(z.r&&i==z.n)return false;
   if(x.x<0||x.x>63){if(z.r)return false;break;}
   int j=2*x.s+bool(x.cells&bit(x.x));seen|=bit(j);
   if(z.r&&!(open&~seen))return false;
   Move a=table[j];x.cells=(x.cells&~bit(x.x))|(U(a.bit)<<x.x);x.s=a.s;x.x+=a.d;
  }
  open&=z.r?~seen:seen;
  if(!open)return false;
 }
 return open;
}
long long countv[3],hits;
void enumerateEdits(int depth,int j,U changed){
 countv[depth]++;
 if(check(changed))hits++;
 if(depth>=2)return;
 for(int k=j;k<34;k++){
  auto x=table[k];
  for(int w:{0,1})for(int d:{-1,1})for(int s=0;s<17;s++){
   Move v{w,d,s};if(v==x)continue;table[k]=v;
   enumerateEdits(depth+1,k+1,changed|bit(k));
  }
  table[k]=x;
 }
}
int main(){
 string m;cin>>m;
 m.erase(remove(m.begin(),m.end(),'_'),m.end());assert(m.size()==102);
 for(int j=0;j<34;j++)table[j]={m[3*j]-48,m[3*j+1]=='R'?1:-1,m[3*j+2]-65};
 enumerateEdits(0,0,0);
 cout<<"Nonhalting edits 0, 1, 2: "<<countv[0]<<" "<<countv[1]<<" "<<countv[2]<<endl;
 cout<<"Candidates with a possible single deletion: "<<hits<<endl;
}
