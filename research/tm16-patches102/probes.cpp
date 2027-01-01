// Finite exploratory search. Only the subsequent two concrete machines and
// their violation of the time bound are certified in Lean.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <string>
using namespace std;
const string quick =
 "1LF1LG_0RK1RB_0LA1RC_0RC1LO_0LJ0RO_1RF1LM_0LH0LG_1LI1LH_"
 "0RB0RL_0RJ0RO_0RN0RD_0RF1RL_0RC1LG_1RN1RC_1LP1RO_0LE0LM";
struct Action { int bit, move, state; };
using Mask = uint32_t;
array<Action,32> base, program;
array<int,8> count_after{};
Action decode(int i) { return {i>>5, (i&16) ? 1 : -1, i&15}; }
int number(Action a) { return 32*a.bit + 16*(a.move>0) + a.state; }
string slot(int i) { return string(1,char('A'+i/2))+char('0'+i%2); }
string patch(int i) {
    auto a=program[i];
    return slot(i)+"="+char('0'+a.bit)+(a.move>0 ? "R":"L")+char('A'+a.state);
}

constexpr int bound=5000;
array<uint8_t,2*bound+129> storage{};
uint8_t* const tape=storage.data()+bound+64;

bool is_line(int h,int n,int ones) {
    if (ones!=n-2 || !tape[h+3] || tape[h+2]) return false;
    for (int j=5-n; j<=1; ++j) if (!tape[h+j]) return false;
    return true;
}

// For ordinary inputs we exclude every slot already read before reaching
// the target G configuration. In a forced failure we instead keep slots
// read by the deadline, strictly before reaching the next line.
Mask probe(int p,int q,int goal,int limit,Mask holes,int start=2) {
    assert(limit<=bound && p<=16 && q<=16 && goal<=16);
    int h=0, s=start, ones=p+q-2;
    fill(tape-limit-32,tape+limit+33,0);
    for (int j=1;j<p;j++) tape[-j]=1;
    for (int j=1;j<q;j++) tape[j]=1;
    Mask seen=0;
    for (int t=0;t<=limit;++t) {
        if (s==6 && is_line(h,goal ? goal:p+q+2,ones))
            return goal ? holes : holes & seen;
        int bit=tape[h], i=2*s+bit;
        Mask f=Mask(1)<<i;
        if (goal) {
            holes &= ~f;
            if (!holes) return 0;
        } else seen |= f;
        auto a=program[i];
        ones+=a.bit-bit;
        tape[h]=a.bit;
        h+=a.move;
        s=a.state;
    }
    return goal ? 0 : holes & seen;
}
void examine(int i=-1,int j=-1) {
    Mask m=~Mask(0);
    ++count_after[0];
    if (!(m=probe(3,3,8,350,m))) return;
    ++count_after[1];
    if (!(m=probe(4,2,8,520,m))) return;
    ++count_after[2];
    if (!(m=probe(3,9,0,5000,m))) return;
    ++count_after[3];
    Mask possible=0;
    for (int s=0;s<16;s++) possible |= probe(1,1,8,1800,m,s);
    if (!(m &= possible)) return;
    ++count_after[4];
    if (!(m=probe(5,3,10,1000,m))) return;
    ++count_after[5];
    if (!(m=probe(3,5,10,1000,m))) return;
    ++count_after[6];
    if (i>=0) cout<<patch(i)<<' ';
    if (j>=0) cout<<patch(j)<<' ';
    for (int k=0;k<32;k++) if ((m>>k)&1) {
        cout<<"hole "<<slot(k)<<" starts ";
        for(int s=0;s<16;s++) if(probe(1,1,8,1800,Mask(1)<<k,s)) cout<<char(65+s);
    }
    cout<<'\n';
    if (!probe(6,2,10,1000,m)) return;
    ++count_after[7];
}
int main() {
    for(int i=0;i<32;i++) {
        int j=i*3+i/2;
        base[i]={quick[j]-'0',quick[j+1]=='R'?1:-1,quick[j+2]-'A'};
    }
    program=base;
    examine();
    for(int i=0;i<32;i++) for(int a=0;a<64;a++) if (a!=number(base[i])) {
        program[i]=decode(a);
        examine(i);
        for(int j=i+1;j<32;j++) for(int b=0;b<64;b++) if(b!=number(base[j])) {
            program[j]=decode(b);
            examine(i,j);
            program[j]=base[j];
        }
        program[i]=base[i];
    }
    for(size_t i=0;i<count_after.size();++i) cout<<i<<" "<<count_after[i]<<'\n';
    assert(count_after[0]==1+32*63+496*63*63);
}
