// Pair challenge 9250. Numerical targets from the actual C(2,n) context.
// Head and tape are absolute positions with the origin at bit 15.
// Loop testing from state G, after passing three initial ones.
#include <array>
#include <iostream>
#include <sstream>
#include <string>
#include <cstdlib>
#include <ctime>
#include <cstdint>
using namespace std;
using U=uint64_t;
constexpr int G=6,H=7,I=8,J=9,K=10,L=11,M=12,N=13,O=14,P=15;
constexpr int order[]={3,4,5,6,7,8,9,11,13,10,12,14,15,16,17,18,19,20,21,22,23,24,25};
constexpr bool prime(int n){for(int i=2;i*i<=n;i++)if(n%i==0)return false;return true;}
constexpr U initial(int n){return (2ull<<(n+1))-2;}
struct Tape {
 int p=4,s=G;U t; int left;
 explicit Tape(int n):t(initial(n)),left(6*n+25){}
 void step(int a){t=(t&~(1ull<<p))|(U(a&1)<<p); p+=(a&2)-1; s=a>>2;left--;}
};
bool ok[2][72];
void initialize(int kind){
  auto set=[&](int bit,int s,int bits){for(int i=0;i<4;i++)if((bits>>i)&1)ok[bit][4*s+i]=true;};
  for(int s=K;s<=N;s++){
    set(0,s,0b1011);
    set(1,s,0b1010);
  }
  for(int s:{2,9,15}){
    set(0,s,0b0011);
    set(1,s,0b0010);
  }
  set(0,P,0b1000);set(0,O,0b0100);
  set(1,P,0b1000);set(1,O,0b1000);
  for(int s:{G,H,I}){set(1,s,0b1100);}
  if(kind>=1){
    for(int s:{H,I})set(0,s,0b1011);
    for(int s=K;s<=N;s++){set(0,s,0b0100);set(1,s,0b0101);}
  }
}
int tab[36]; U nodes,vis[64],limit; int best,mode;
int parse(const string &s){return s[0]=='-'?-1:4*(s[2]-65)+2*(s[1]=='R')+(s[0]=='1');}
string print(int x){return x<0?"---":string{char('0'+(x&1)),char(x&2?'R':'L'),char('A'+(x>>2))};}
void dump(int n){
 cout<<"level "<<n<<" node "<<nodes<<" ";
 for(int i=0;i<36;i++)cout<<(tab[i]==-2?"???":print(tab[i]))<<" ";
 cout<<endl;
}
U pairbits(int p,int q){return (initial(p)>>1)|(initial(q)<<(p+1));}
Tape make(int n){Tape r(n);r.p=22;r.t=pairbits(2,n)<<15;r.left=8*n+48;return r;}
void dfs(int i,Tape r,int next){
 if(++nodes>limit)return;
 for(;;){
   int n=order[i];
   U goal=prime(n)?pairbits(n+2,2):pairbits(1,n+1);
   int high=64-(n+(prime(n)?7:5));
   for(;;){
     if(r.p<0||r.p>63)return;
     if(r.s==O&&r.p<=high&&r.t==(goal<<r.p))break;
     if(!r.left)return;
     int j=2*r.s+((r.t>>r.p)&1);
     int a=tab[j];
     if(a==-2){
       for(int x=0;x<72;x++){
         if(!ok[j%2][x])continue;
         tab[j]=x;auto t=r;t.step(x);
         dfs(i,t,next);
         if(nodes>limit)break;
       }
       tab[j]=-2;return;
     }
     if(a<0)return;
     r.step(a);
   }
   ++vis[n];
   if(i>best){best=i;dump(n);}
   if(++i==int(size(order))){dump(25);return;}
   r=make(order[i]);
 }
}
int main(int argc,char **argv){
 if(argc<7)return 2;
 int first=atoi(argv[1]),last=atoi(argv[2]),turn=atoi(argv[3]);
 mode=atoi(argv[4]);initialize(mode);limit=strtoull(argv[5],nullptr,10);
 for(int mask=first;mask<=last;mask++){
   stringstream base("1RP 1LF 0LA 1RG 0LP 1LC 0LF 0RQ 1LB 0LJ 1LQ 0RO 0RO 0RH 0LK 1RI 0LL 1RH 1LP 1LJ 1RP 1LL 1RN 1LM 1RN 1LK 0RO 1RN 0RD 1RR 0RO 1LC 1LE 1RQ --- 1RB");
   for(auto&u:tab){string s;base>>s;u=parse(s);}
   tab[2*G+1]=4*H+2+(mask&1);
   tab[2*H+1]=4*I+2+((mask>>1)&1);
   tab[2*I+1]=4*H+2+((mask>>2)&1);
   tab[2*H]=4*K+(turn&1);tab[2*I]=4*L+((turn>>1)&1);
   for(int j=2*K;j<2*O;j++)tab[j]=-2;
   for(auto &v:vis)v=0;
   nodes=0;best=5;auto t=clock();
   if(atoi(argv[6])==3){
   tab[2*I+1]=4*K+2+((mask>>2)&1);tab[2*K+1]=4*H+2+((mask>>3)&1);
   tab[2*H]=4*L+(turn&1);tab[2*I]=4*M+((turn>>1)&1);tab[2*K]=4*N+((turn>>2)&1);
   dfs(0,make(3),14);
   }else return 2;
   cout<<"mask "<<mask<<" turn "<<turn<<" mode "<<mode<<" nodes "<<nodes<<" capped "<<(nodes>limit)<<" cpu "<<double(clock()-t)/CLOCKS_PER_SEC<<" counts";
   for(int j:order){cout<<" "<<j<<":"<<vis[j];} cout<<endl;
 }
}
