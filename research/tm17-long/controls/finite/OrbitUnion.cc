// Count the exact union of labeled-controller Hamming balls.
// Requires a compiler with unsigned 128-bit integers and built-in popcount.
#include <algorithm>
#include <array>
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <string>
#include <vector>
using namespace std;
using U=__uint128_t;
using N=uint64_t;
using Controller=array<int,12>;
const string variables="CDJOPQ",labels="CJOPQ";
const string original="0LJ1LC1RO0RO0RJ1RO1LP1LQ0LC1LP0LA1RM";
Controller relabel(string perm){
    auto sub=[&](char x){auto i=labels.find(x);return i==string::npos?x:perm.at(i);};
    Controller ret{};
    for(int j=0;j<12;j++){
        char k=sub(variables[j/2]);
        int dest=2*variables.find(k)+j%2;
        int op=4*(sub(original[j*3+2])-'A')+2*(original[j*3+1]=='R')+(original[j*3]=='1');
        ret.at(dest)=op;
    }
    return ret;
}
int pop(U z){return __builtin_popcountll(uint64_t(z))+__builtin_popcountll(uint64_t(z>>64));}
constexpr int maxRadius=6;
struct Bucket{U value[maxRadius+1];};
struct Option{U mask;int weight;};
vector<Option> move0[12];
int edits[12],numEdits;
N histogram[121]={};
void visit(int k,Bucket current,N weight){
    if(k==numEdits){
        int count=pop(current.value[0]);
        if(!count)abort();
        histogram[count]+=weight;
        return;
    }
    const auto& row=move0[edits[k]];
    for(auto opt:row){
        U bits=opt.mask;
        if(bits&current.value[0])continue;
        Bucket next{};
        for(int i=0;i<numEdits-k;i++)
            next.value[i]=(current.value[i]&~bits)|(current.value[i+1]&bits);
        visit(k+1,next,weight*opt.weight);
    }
}
int main(int argc,char**argv){
    int radius=argc==2?atoi(argv[1]):5;
    if(radius<0||radius>maxRadius)return 1;
    vector<Controller> family;
    string perm=labels;
    do{family.push_back(relabel(perm));}while(next_permutation(perm.begin(),perm.end()));
    if(family.size()!=120)abort();
    auto base=family.at(0);
    int differences[120]={};
    for(int j=0;j<12;j++){
        U proposed[68]={};
        for(int i=0;i<120;i++){
            if(family[i][j]!=base[j]){
                differences[i]|=1<<j;
                proposed[family[i][j]]|=U(1)<<i;
            }
        }
        int other=68;
        for(U mask:proposed)if(mask){move0[j].push_back({mask,1});--other;}
        move0[j].push_back({0,other});
    }
    for(int S=0;S<4096;S++){
        numEdits=__builtin_popcount(S);if(numEdits>radius)continue;
        int n=0;
        for(int j=0;j<12;j++)if(S>>j&1)edits[n++]=j;
        Bucket b{};
        for(int i=0;i<120;i++){
            int c=__builtin_popcount(differences[i]&~S);
            if(c<=numEdits)b.value[c]|=U(1)<<i;
        }
        visit(0,b,1);
    }
    N total=0;
    cout<<"radius "<<radius<<"\n";
    for(int j=1;j<=120;j++)if(histogram[j]){
        if((120*histogram[j])%j)abort();
        auto count=120*histogram[j]/j;
        cout<<"nearest "<<j<<" representative "<<histogram[j]<<" union "<<count<<"\n";
        total+=count;
    }
    cout<<"distinct "<<total<<"\n";
}
