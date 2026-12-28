// Bounded table-neighborhood audit for Long17. Standalone C++17.
#include <array>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <string>
#include <vector>
#include <functional>
using namespace std;
using U=__uint128_t;
const string table="1RK1RA_0LE0RB_0LJ1LC_1RO0RO_0LG---_1LM0RF_1LG0LH_1LH1LI_0RA1RL_0RJ1RO_0RD1RN_1RF0RL_0LG1RB_0RB0RN_1LP1LQ_0LC1LP_0LA1RM";
U mask(int n){return (U(1)<<n)-1;}
struct X {
    U left,right;
    int state;
    X step(int op)const{
        if(op&2)return {2*left+(op&1),right>>1,op>>2};
        return {left>>1,(right>>1)*4+2*U(op&1)+(left&1),op>>2};
    }
    bool operator==(const X&x)const{return state==x.state&&left==x.left&&right==x.right;}
};
struct Test { X start,goal; int cap; };
X pair0(int p,int q){return {U(3)<<(p-1),mask(q)<<1,1};}
vector<Test> tests;
void setup(){
    auto pl=[](int p,int q){
        tests.push_back({{mask(p)<<1,mask(q)<<1,3},{(mask(p)<<(q+2))|(U(3)<<(q-1)),0,1},q+9});
    };
    auto pp=[](int p,int q){
        tests.push_back({{(mask(p)<<(q+2))|(mask(q)<<1),0,3},pair0(p+q,2),2*(p+q)+19});
    };
    auto lc=[](int p,int q,int d){
        int a=d-1;
        tests.push_back({{mask(p-a)<<1,mask(a)|(mask(q)<<(a+1)),3},pair0(p-1,q+1),5*(d-2)+2*p+16});
    };
    pl(3,3);pl(5,7);lc(4,2,2);lc(6,2,3);pp(3,3);pp(5,7);
    lc(9,3,3);lc(10,2,5);lc(25,5,5);pp(2,2);
    tests.push_back({{0,0,0},pair0(2,2),82});
}
array<int,34> m,orig;
const string outer="CDJOPQ";
string text0(int op){
    if(op<0)return "---";
    string s="000";
    s[0]='0'+(op&1);s[1]=(op&2)?'R':'L';s[2]='A'+(op>>2);
    return s;
}
uint64_t visited=0,tot[20];
int main(){
    setup();
    for(int i=0;i<34;i++){
        int j=i/2*7+i%2*3;
        m[i]=orig[i]=table[j]=='-'?-1:4*(table[j+2]-65)+2*(table[j+1]=='R')+table[j]-48;
    }
    vector<int> vars;
    for(char c:outer){vars.push_back(2*(c-65));vars.push_back(2*(c-65)+1);}

    constexpr int budget=6;
    uint64_t sizes[13][budget+1]={};
    for(int i=0;i<=12;i++)for(int d=0;d<=budget;d++){
        sizes[i][d]=(!i||!d)?1:sizes[i-1][d]+68*sizes[i-1][d-1];
    }
    for(int i:vars)m[i]=-2;
    auto visit=[&]() {
        for(int i:vars)if(m[i]!=-2&&m[i]!=orig[i])cout<<char(65+i/2)<<i%2<<"="<<text0(m[i])<<" ";
        constexpr int mid=4096;
        vector<unsigned char> a(mid*2,0);
        int h=mid,s=0,stop=-1;
        for(int step=0;step<=25000000;step++){
            if(h<0||h>=mid*2)abort();
            const int j=2*s+a[h],op=m[j]==-2?orig[j]:m[j];
            if(op<0){
                if(j!=9)cout<<"OTHER "<<j<<" ";
                stop=step;break;
            }
            a[h]=op&1;h+=(op&2)?1:-1;s=op/4;
        }
        if(stop<0)cout<<"OPEN ";
        cout<<"after "<<stop<<" steps at "<<h-mid<<endl;
    };
    uint64_t counted=0,branches=0;
    function<void(int,int,int,X,int)> run;
    run=[&](int remaining,int depth,int j,X x,int k){
        ++branches;
        auto amount=sizes[remaining][depth];
        for(;;){
            if(j==int(tests.size())){
                ++counted;
                if(amount!=1)abort();
                visit();return;
            }
            auto&e=tests[j];
            int slot=2*x.state+(x.right&1),op=m[slot];
            if(op==-2&&depth){
                for(int val=-1;val<68;val++){
                    m[slot]=val;
                    run(remaining-1,depth-(val!=orig[slot]),j,x,k);
                }
                m[slot]=-2;return;
            }
            if(op==-2)op=orig[slot];
            if(op<0){counted+=amount;return;}
            x=x.step(op);k++;
            if((x.left|x.right)>>127)abort();
            if(x==e.goal){
                tot[j++]+=amount;
                if(j<int(tests.size()))x=tests[j].start;
                k=0;
            }else if(x==e.start||k>=e.cap){counted+=amount;return;}
        }
    };
    run(vars.size(),budget,0,tests[0].start,0);
    if(counted!=sizes[12][budget])abort();
    visited=counted;
    cerr<<"calls "<<branches<<endl;
    cerr<<"tested "<<visited<<endl;
    for(int j=0;j<int(tests.size());j++)cerr<<j+1<<" "<<tot[j]<<endl;
}
