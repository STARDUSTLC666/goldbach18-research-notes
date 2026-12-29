// Finite exact search, compile with g++ -O3 -std=c++17
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
using U=uint64_t;
constexpr U b(unsigned p){return U(1)<<p;}
constexpr U seg(unsigned l,unsigned r){return b(r)-b(l);}
constexpr U mask=b(34)-1;
using A=array<int,34>;
A parse(string str){
 A a;
 for(int i=0;i<34;i++){
  int j=7*(i>>1)+3*(i&1);a[i]=(str[j]-'0')+2*(str[j+1]=='R')+4*(str[j+2]-'A');
 }
 return a;
}
string spec(const A&a){
 string s;
 for(int i=0;i<34;i++){
  if(i&&!(i&1))s+='_';int r=a[i];if(r<0){s+="---";continue;}
  s+=char(48+(r&1));s+=r&2?'R':'L';s+=char(65+r/4);
 }
 return s;
}
struct C{ U u;unsigned h,s; bool operator==(const C&o)const{return u==o.u&&h==o.h&&s==o.s;} };
constexpr C act(C c,int a){return {a&1?c.u|b(c.h):c.u&~b(c.h),c.h+(a&2?1:-1),unsigned(a>>2)};}
constexpr int pos(C c){return c.s*2+((c.u>>c.h)&1);}
constexpr C point(unsigned p,unsigned q,unsigned l=24){return{b(l)|seg(l+2,l+p+1)|seg(l+p+2,l+p+q+2),l+p,12};}
struct Goal { C start,end;int limit; };
constexpr Goal tests[]={
 {point(1,11),{},512}, {point(1,19),{},512},
 {point(3,3),point(5,3),512},
 {point(4,4),point(3,5),512},
 {point(3,9),point(1,11),1024},
 {point(5,3),point(7,3),1024},
 {point(7,9),point(5,11),2048},
 {point(9,3),point(8,4),2048},
 {point(7,5),point(11,3),2048},
};
constexpr int nt=size(tests);
A refm,tab;
struct Trace{C c;U prior;int t;};
Trace old[nt][35];
U visits[nt];
int changed[34],nch;
struct Failed{int n,ids[34],which;U keys;};
uint64_t nodes, leaves, success, work[nt], limit;
void precompute(){
 for(int i=0;i<nt;i++){
  auto r=tests[i];C c=r.start;U used=0;
  for(int j=0;j<=34;j++)old[i][j]={c,0,999999};
  for(int t=0;t<=r.limit;t++){
   if(c==r.end)break;
   assert(c.h<64);
   int j=pos(c);
   if(!(used&b(j)))old[i][j]={c,used,t};
   used|=b(j);c=act(c,refm[j]);
  }
  visits[i]=used;
  assert((i<2)||(c==r.end));
 }
}
inline Trace beginAt(int i){
 auto best=&old[i][34];
 for(int k=0;k<nch;k++){auto cur=&old[i][changed[k]];if(cur->t<best->t)best=cur;}
 return *best;
}
// Once the last edit is necessarily a halt, seek it on the unmodified
// (total) run, by intersection of the two stop traces and subtraction
// of every slot used up to each required normal endpoint.
bool lastHalt(U free){
 leaves++;
 U options=free;
 for(int i=0;i<nt&&options;i++){
  auto r=tests[i];auto [c,used,t]=beginAt(i);
  if(t>r.limit){options=i<2?options&visits[i]:options&~visits[i];continue;}
  C prev=c;int safe=t;
  for(;t<=r.limit;t++){
   if(i>=2&&c==r.end)break;
   if(i>=2&&t>=r.limit)return false;
   if(c.h>=64)break;
   if(t!=safe&&c==prev)break;
   if(!(t&(t+1)))prev=c;
   int j=pos(c);used|=b(j);
   if(i>=2&&!(options&~used))return false;
   c=act(c,tab[j]);
  }
  if(i>=2&&!(c==r.end))return false;
  options=i<2?options&used:options&~used;
 }
 if(options){
  int j=__builtin_ctzll(options);tab[j]=-1;
  cout<<"found "<<spec(tab)<<endl;tab[j]=refm[j];success++;return true;
 }
 return false;
}
bool failed(int i,U free,Failed&w){
 auto r=tests[i];auto [c,used,t]=beginAt(i);
 if(t>r.limit){if(i>=2)return false;c=r.start;t=0;}
 U prior=used; C prev=c;int safe=t;w.n=0;w.which=i;
 if(prior&free){
  C d=r.start;
  for(int a=0;a<t;a++){
   int j=pos(d);
   if(free&prior&b(j)){w.ids[w.n++]=j;prior&=~b(j);}
   d=act(d,refm[j]);
  }
 }
 for(;t<=r.limit;t++){
  if(i>=2&&c==r.end)return false;
  if(c.h>=64||(t!=safe&&c==prev))break;
  if(!(t&(t+1)))prev=c;
  int j=pos(c);
  if((free&b(j))&&!(used&b(j)))w.ids[w.n++]=j;
  used|=b(j);
  if(tab[j]<0){if(i<2)return false;break;}
  c=act(c,tab[j]);
 }
 w.keys=used&free;
 return true;
}
void dfs(U free,int edits,bool halted){
 if(++nodes>limit||success>=10)return;
 if(edits==1&&!halted){lastHalt(free);return;}
 Failed best,tmp;best.n=99;U packed=0;int floor=!halted;
 for(int i=0;i<nt;i++){
  if(!failed(i,free,tmp))continue;
  if(!tmp.keys||!edits)return;
  if(i>=2&&!(packed&tmp.keys)){
   packed|=tmp.keys;
   if(++floor>edits)return;
  }
  if(tmp.n<best.n)best=tmp;
  if(i==0&&!halted&&tmp.n<=2)break;
 }
 if(best.n==99){cout<<"found "<<spec(tab)<<endl;success++;return;}
 ++work[best.which];
 for(int k=0;k<best.n;k++){
  int id=best.ids[k];free&=~b(id);changed[nch++]=id;
  if(!halted&&best.which<2){
   tab[id]=-1;dfs(free,edits-1,true);
  }
  for(int v=0;v<68;v++)if(v!=refm[id]){
   tab[id]=v;dfs(free,edits-1,halted);
   if(nodes>limit||success>=10)break;
  }
  nch--;tab[id]=refm[id];
  if(nodes>limit||success>=10)break;
 }
}
int main(){
 string s;int m;cin>>s>>m>>limit;
 tab=refm=parse(s);assert(spec(tab)==s);
 precompute();dfs(mask,m,false);
 cout<<"depth "<<m<<" nodes "<<nodes<<" last "<<leaves<<" found "<<success<<" complete "<<(nodes<=limit&&success<10)<<endl;
 for(auto j:work)cout<<j<<" ";cout<<endl;
}
