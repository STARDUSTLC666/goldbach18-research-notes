// Finite exploration only. Absolute coordinates, one freely written
// transition at a time, counting the unobserved choices symbolically.
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
#ifdef NDEBUG
#error "Assertions are needed"
#endif
constexpr int limit=4096, origin=limit+64;
using U=uint64_t;
U power(U b,int k){ U n=1; while(k-->0)n*=b; return n; }
U eligible(int k){return power(69,k)-power(68,k);}
const string basic="0RK0RA_0RB1LM_1RE???_???1RQ_1LO???_0LM0RF_1LG0LH_1LI1LH_0RL1RA_??????_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0RB1LP_0LE0LP_0RL1RC";
const string rev="0RK0RA_0RB1LM_1LE???_1RC1RQ_0RB1LJ_0LM0RF_1LG0LH_1LI1LH_0RL1RA_0LO???_0RD1RN_1RF1RL_0LG1RB_0RB0RN_0LC0LO_??????_0RL0RD";
int op(const string& s){return s[0]=='?'?-1:4*(s[2]-'A')+2*(s[1]=='R')+s[0]-'0';}
int moves[34];
struct Config{
 array<unsigned char,2*origin+1> tape{};
 int h=origin,state=3,ones=4;
 explicit Config(int p){for(int j:{-p-4,1,5,6})tape[h+j]=1;}
 bool target(int p)const{
    if(state!=1||ones!=5||!tape[h]||!tape[h+5]||!tape[h+6]||!tape[h-p-4])return false;
    for(int d=1;d<=p+1;d++)if(tape[h-d-1])return true;
    return false;
 }
 void step(int code){
    int written=code&1;
    ones+=written-tape[h];tape[h]=written;
    h+=code&2?1:-1;state=code/4;
 }
};
struct Totals{
 U shortHit=0,longHit=0,halt=0,open=0;
 void explore(int p,int k,Config x,int t){
    assert(k>0);
    for(;;){
        if(x.target(p)){
            if(t>=2*p+8){
              int d=1;while(!x.tape[x.h-d-1])d++;
              cout<<"hit "<<p<<" "<<t<<" "<<d<<" "<<k<<" "<<x.h-origin<<" ";
              for(int i=0;i<34;i++){
                if(i&&!(i%2))cout<<"_";
                int a=moves[i];if(a<0)cout<<"---";else cout<<(a&1)<<(a&2?"R":"L")<<char(65+a/4);
              }
              cout<<endl;
            }
            (t<2*p+8?shortHit:longHit)+=eligible(k);
            return;
        }
        int i=2*x.state+x.tape[x.h];
        if(moves[i]<0){
            halt+=power(69,k-1);
            if(k==1)return;
            if(t==limit){open+=68*eligible(k-1);return;}
            for(int code=0;code<68;code++){
                moves[i]=code;
                Config y=x;y.step(code);
                explore(p,k-1,y,t+1);
            }
            moves[i]=-1;
            return;
        }
        if(t==limit){open+=eligible(k);return;}
        x.step(moves[i]);++t;
    }
 }
};
int main(){
 cout<<"p family tables first_short first_long halt_before_hit unresolved_at_"<<limit<<"\n";
 for(int p:{3,7,13,23,37}) for(int mode:{0,1}){
    string s=mode?rev:basic;
    int k=0;
    for(int i=0;i<34;i++){
       moves[i]=op(s.substr(7*(i/2)+3*(i%2),3));
       k+=moves[i]<0;
    }
    assert(k==(mode?4:5));
    Totals t;t.explore(p,k,Config(p),0);
    assert(t.shortHit+t.longHit+t.halt+t.open==eligible(k));
    cout<<p<<" "<<(mode?"reverse":"basic")<<" "<<eligible(k)<<" "
        <<t.shortHit<<" "<<t.longHit<<" "<<t.halt<<" "<<t.open<<endl;
 }
}
