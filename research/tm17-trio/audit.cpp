// Fixed coordinates, no macro steps. Every checkpoint compares the state
// and all cells, including cells outside the current working interval.
#include <array>
#include <cassert>
#include <iostream>
#include <set>
#include <string>
using namespace std;
#ifdef NDEBUG
#error "Compile with assertions enabled"
#endif

const string code =
 "1RK1RA_0LE0RB_1LB0RC_1RM1LO_1LG---_0RF1LM_0LG0LH_1LH1LI_0RA1RL_"
 "0RJ1RO_1RN0RD_1RF0RL_1LG1RB_0RN0RB_1LQ1RC_0RJ1LP_0LP1LQ";

struct Tape {
 array<int,1024> data{};
 int h=400;
 char s='I';
 bool complete;
 long long t=0;
 Tape(int n,bool single,bool total) : complete(total) {
  assert(code.size()==118);
  data.at(h+n+1)=1;
  if(!single) data.at(h+n-1)=data.at(h+n+2)=1;
 }
 int bit() const {return data.at(h);}
 int key() const {return 7*(s-'A')+3*bit();}
 bool stopped() const {return !complete&&code.at(key())=='-';}
 bool west() const {
  if(s!='H')return false;
  for(int i=0;i<=h;i++)if(data.at(i))return false;
  return true;
 }
 void step() {
  int i=key();
  assert(!stopped() && t<100000000);
  if(code[i]=='-') {
   assert(complete&&s=='E'&&bit());
   data.at(h)=1;--h;s='Q';
  } else {
   data.at(h)=code.at(i)-'0';
   h+=(code.at(i+1)=='R'?1:-1);
   s=code.at(i+2);
  }
  ++t;
 }
 bool same(char q,const set<int>& marks) const {
  if(s!=q||bit())return false;
  for(int i:marks)if(!data.at(h+i))return false;
  for(int i=0;i<int(data.size());i++)if(data[i]&&!marks.count(i-h))return false;
  return true;
 }
 void find(char q,const set<int>& marks){
  while(!same(q,marks))step();
 }
 void pair(int p,int q){
  set<int> r={-p-1,-p};
  for(int i=1;i<=q;i++)r.insert(i);
  find('B',r);
 }
 void signal(int p,int q){
  set<int> r;
  for(int i=0;i<q;i++)r.insert(-2-i);
  for(int i=0;i<p;i++)r.insert(-3-q-i);
  find('D',r);
 }
};
bool prime(int p){
 if(p<2)return false;
 for(int d=2;d*d<=p;d++)if(p%d==0)return false;
 return true;
}
int tests=0,returns=0,rejections=0;
long long transitions=0;
void check(int n,bool single,bool total,bool verbose=false){
 Tape t(n,single,total);
 int q=single?0:2,p=n-q;
 for(int i=0;i<p+2;i++)t.step();
 t.pair(p,q);assert(t.t==p+2);
 ++tests;
 if(verbose)cout<<"n="<<n<<" "<<(single?"one mark":"three marks")<<", "<<(total?"total":"partial")<<" table";
 for(;;) {
  if(verbose)cout<<" -> ("<<p<<","<<q<<")@"<<t.t;
  if(!prime(p)){
   --p;++q;++rejections;
  }else if(q==1){
   if(!total){
    assert(prime(n-1));
    while(!t.stopped())t.step();
    assert(t.s=='E'&&t.bit()==1);
    if(verbose)cout<<" -> E1 halt @"<<t.t<<"\n";
    break;
   }
   p-=2;q+=2;
  }else if(!prime(q)){
   p-=2;q+=2;++returns;
  }else{
   assert(p+q==n);
   t.signal(p,q);
   if(verbose)cout<<" -> success @"<<t.t;
   for(int i=1;i<=3;i++)t.signal(p,q+2*i);
   if(verbose)cout<<" -> D after three extensions @"<<t.t<<"\n";
   break;
  }
  assert(p>=1&&p+q==n);
  t.pair(p,q);
 }
 transitions+=t.t;
}
int main(){
 for(int n=4;n<=48;n+=2){
  check(n,false,false);
  check(n,true,false,n==4);
  if(n>4)check(n,true,true,n==6);
 }
 check(98,false,false,true);
 check(98,true,false,true);
 check(98,true,true,true);
 cout<<"Runs "<<tests<<", left descents "<<rejections<<", right descents "<<returns
     <<", elementary steps "<<transitions<<"\n";
 for(int q=2;q<=120;q++)for(bool total:{false,true}){
  Tape t(4,true,total);
  t.data.fill(0);t.s='B';
  t.data[t.h-1]=t.data[t.h-2]=1;
  for(int i=1;i<=q;i++)t.data[t.h+i]=1;
  if(total){
   while(!t.west())t.step();
   assert(t.t==2*q+15);
   for(int i=0;i<20;i++){t.step();assert(t.west());}
  }else{
   t.step();assert(t.stopped());
  }
 }
 cout<<"Boundary checks 238\n";
}
