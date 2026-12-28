// Finite exploration. No limit on the head other than the time horizon.
// Every candidate is tested from scratch. A configuration may have arbitrary
// tails outside the finite guards of beginRow l r n.
#include <algorithm>
#include <array>
#include <cassert>
#include <fstream>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
constexpr int cap = 300000, limit = 8192, pad=limit+16;
static array<int,34> table;
static int code(const string& s) {
    if(s=="---") return -1;
    assert(s.size()==3 && s[0]>='0' && s[0]<='1' && (s[1]=='R'||s[1]=='L')
           && s[2]>='A' && s[2]<='Q');
    return 4*(s[2]-'A')+2*(s[1]=='R')+(s[0]-'0');
}
static string label(int a) {
    if(a<0) return "---";
    string s="0LA";
    s[0]+=a%2; s[1]=a&2?'R':'L'; s[2]+=a/4;
    return s;
}
int main() {
    string src;
    ifstream in("../tm17-recover/label.txt");
    if(!(in>>src) || src.size()!=118) return 1;
    for(int i=0;i<34;i++)table[i]=code(src.substr(i/2*7+(i%2)*3,3));
    assert(table[32]==-1);
    int stops=0,entrances=0,six=0;
    vector<unsigned char> tape(2*(cap+pad)+1);
    for(int a=-1;a<68;a++)for(int start=0;start<17;start++){
        table[32]=a;
        fill(tape.begin(),tape.end(),0);
        int h=cap+pad,q=start;
        bool any=false,jump=false;
        array<int,limit+1> first;
        first.fill(-1);
        for(int t=0;t<=cap;t++){
            int k=2*q+tape[h];
            if(k==2 && tape[h+1] && tape[h+2] && !tape[h+3] && !tape[h+4]
               && !tape[h+5] && !tape[h+6] && !tape[h-1]) {
                int p=2;
                while(p<=limit-2 && !tape[h-p])p++;
                int n=p+2;
                if(n<=limit && n%2==0 && tape[h-p-1]
                   && !tape[h-p-2] && !tape[h-p-3]){
                    if(first[n]<0) {
                        first[n]=t;
                        cout<<label(a)<<" "<<char('A'+start)<<" row "<<n<<" step "<<t<<" head "<<h-(cap+pad)<<"\n";
                    }
                    any=true;
                    if(n>=10 && first[n-6]>=0)jump=true;
                }
            }
            int m=table[k];
            if(m<0){stops++;cout<<"stop "<<label(a)<<" "<<char(65+start)<<" "<<t<<"\n";break;}
            if(t==cap)break;
            tape[h]=m&1;
            h+=(m&2)?1:-1;
            q=m/4;
        }
        entrances+=any;
        six+=jump;
    }
    cout<<"cases "<<69*17<<" horizon "<<cap<<" stopped "<<stops<<" no stop observed "<<69*17-stops
        <<" starts with an even row "<<entrances<<" with two rows spaced by six "<<six<<"\n";
}
