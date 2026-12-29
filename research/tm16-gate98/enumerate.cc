// Bounded trajectories of the eleven local returns, one missing slot.
// The absolute tape includes every cell reachable during a test.
#include <array>
#include <bitset>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
struct Test {int lim, count, count2; int target[32];bitset<256> init;};
Test tests[11];
int orig[32],m[32]; int visited=0;
unsigned long long count[5],low[5],leaf[5],cases[5];int lim=3;
using U=unsigned;
unsigned long long choose(int n,int k){
 if(k>n)return 0;
 unsigned long long r=1;for(int i=1;i<=k;i++)r=r*(n-i+1)/i;
 return r;
}
void done(U seen,int d){
 int n=32-__builtin_popcount(seen);
 unsigned long long extra=1;
 leaf[d]++;
 for(int k=0;k+d<=lim;k++){
   count[d+k]+=choose(n,k)*extra;
   if(n>k)low[d+k]+=choose(n,k)*extra*(n-k);
   extra*=63;
 }
}
inline bool match(const Test&t,int s,int h,int c,const bitset<256>&w){
 if(s!=2||c!=t.count2)return false;
 for(int i=0;i<c;i++)if(!w[h+t.target[i]])return false;
 return true;
}
void search(U seen,int d,int j,int i,int s,int h,int c,bitset<256> w){
 cases[d]++;
 for(;;){
  auto&t=tests[j];
  if(match(t,s,h,c,w)){
   if(++j==11){done(seen,d);return;}
   i=0;s=2;h=120;c=tests[j].count;w=tests[j].init;continue;
  }
  if(i==t.lim)return;
  int b=w[h], p=2*s+b;
  if(!(seen&(1u<<p))){
   seen|=1u<<p;
   if(d<lim){
    for(int a=0;a<64;a++)if(a!=orig[p]){
     m[p]=a;
     w[h]=a>>5;
     search(seen,d+1,j,i+1,a&15,h+((a&16)?1:-1),c-b+(a>>5),w);
    }
    m[p]=orig[p];
   }
  }
  int a=m[p];
  w[h]=a>>5;
  s=a&15;c+=int(a>>5)-b;h+=(a&16)?1:-1;++i;
 }
}
int main(int argc,char**argv){
 if(argc>1)lim=atoi(argv[1]);
 if(lim<0||lim>4)return 2;
 string ref;cin>>ref;
 for(int i=0;i<32;i++){
  int j=i*3+i/2;m[i]=orig[i]=(ref[j]-48)*32+(ref[j+1]=='R')*16+ref[j+2]-65;
 }
 for(auto&t:tests){
   cin>>t.lim>>t.count;assert(t.lim<=97&&t.count<=32);
   for(int j=0;j<t.count;j++){int x;cin>>x;assert(abs(x)<=15);t.init[120+x]=true;}
   cin>>t.count2;assert(t.count2<=32);
   for(int j=0;j<t.count2;j++){cin>>t.target[j];assert(abs(t.target[j])<=15);}
 }
 search(0,0,0,0,2,120,tests[0].count,tests[0].init);
 unsigned long long z=1;
 for(int d=0;d<=lim;d++){
   cout<<"edits "<<d<<" partial_calls "<<cases[d]<<" partial_leaves "<<leaf[d]<<" total_variants_passing "<<count[d]<<" variants_with_one_hole_passing "<<low[d]<<" out_of "<<choose(32,d)*z*(32-d)<<"\n";
   z*=63;
 }
}
