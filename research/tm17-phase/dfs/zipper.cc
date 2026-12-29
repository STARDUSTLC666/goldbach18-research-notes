#include <array>
#include <iostream>
#include <string>
#include <vector>
#include <cassert>
#include <cstdint>
using namespace std;
struct Tape {
 uint32_t l,r;
 int state,sym;
 bool operator==(Tape b) const { return l==b.l&&r==b.r&&state==b.state&&sym==b.sym; }
};
struct Pair { Tape entry,desired; };
Tape makeTape(string s,int x,int v) {
 uint32_t l=1,r=1;
 for(int i=0;i<x;i++)l=2*l+s[i]-48;
 for(int i=s.size()-1;i>x;i--)r=2*r+s[i]-48;
 return {l,r,v,s[x]-48};
}
Pair test(int p,int q,int a,bool right=false) {
 string s="00"+string(p+1,'1')+"0"+string(q+1,'1')+"0";
 string d="0011"+string(p-2,'0')+"0"+string(q+2,'1')+"0";
 assert(s.size()==d.size());
 return {makeTape(s,(right?p+q+5:p+3)-a,3),makeTape(d,p+2,1)};
}
vector<Pair> tests={test(6,2,1),test(8,2,1),test(10,2,1),test(9,3,2)};
const string base="1RA1RK0LE0RB??????0RO???1LG---0RF1LM0LG1LH0LH0LI0RA1RL0RI0LQ1RN1RD0RL1RF1LG1RB0RN0RB1LO1LJ??????1LI1LQ";
int op[34];
int64_t countAt[10][4],expanded=0,available[6]={1};
bool move(Tape &x,int a) {
  --a;
  x.state=a%17;
  int w=(a/17)%2;
  uint32_t &inc=(a<34?x.r:x.l),&dec=(a<34?x.l:x.r);
  if(dec==1)return false;
  inc=(inc<<1)|w;
  x.sym=dec%2;
  dec>>=1;
  return true;
}
void dfs(int task,Tape cur,int freecount){
  expanded++;
  Tape slow=cur;
  bool again=false;
  int64_t factor=available[freecount];
  int steps=0;
  while(true){
    if(cur==tests[task].desired){
      countAt[task][0]+=factor;
      if(task+1<int(tests.size()))dfs(task+1,tests[task+1].entry,freecount);
      return;
    }
    int idx=cur.state*2+cur.sym;
    if(op[idx]<0){
      for(int a=0;a<=68;a++){op[idx]=a;dfs(task,cur,freecount-1);}
      op[idx]=-1;
      return;
    }
    if(!op[idx]){countAt[task][1]+=factor;return;}
    if(!move(cur,op[idx])){countAt[task][2]+=factor;return;}
    if(again){int a=op[slow.state*2+slow.sym];assert(a>0);bool ok=move(slow,a);assert(ok);}
    again=!again;
    if(cur==slow){countAt[task][3]+=factor;return;}
    steps++;
  }
}
int main(){
  assert(base.size()==102);
  for(int i=0;i<34;i++){
    string t=base.substr(3*i,3);
    op[i]=t=="???"?-1:t=="---"?0:1+(t[2]-65)+17*(t[0]-48)+34*(t[1]=='R');
  }
  for(int j=1;j<=5;j++)available[j]=69*available[j-1];
  dfs(0,tests[0].entry,5);
  int64_t expected=available[5];
  for(int j=0;j<4;j++){
    int64_t sum=0;
    for(auto q:countAt[j]){cout<<q<<" ";sum+=q;}
    assert(sum==expected);expected=countAt[j][0];
    cout<<endl;
  }
  cout<<"expanded "<<expanded<<endl;
}
