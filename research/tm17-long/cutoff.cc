// A second finite check. A linear sieve and an increasing list of primes
// find the lexicographically first decomposition of each even number.
#include <cstdint>
#include <cstdlib>
#include <iostream>
#include <vector>
int main() {
    constexpr int steps=18641697, bound=2*steps+4;
    std::vector<int> primes;
    std::vector<bool> compound(bound+1,false);
    compound[0]=compound[1]=true;
    for (int i=2;i<=bound;++i){
        if(!compound[i])primes.push_back(i);
        for (int p : primes){
            if (p>bound/i) break;
            compound[i*p]=true;
            if (!(i%p))break;
        }
    }
    int largest=0,first=0,count=0;
    for (int n=4;n<=bound;n+=2){
        int small=0;
        for(int p : primes){
            if(p>n/2)break;
            if(!compound[n-p]){small=p;break;}
        }
        if(!small||compound[small]||compound[n-small])return EXIT_FAILURE;
        if(small>largest){largest=small;first=n;}
        ++count;
    }
    if(count!=steps+1)return EXIT_FAILURE;
    std::cout<<"halt time "<<steps<<"\nmaximum even value "<<bound
             <<"\nverified evens "<<count<<"\nlargest necessary smaller prime "<<largest
             <<"\nfirst requiring this value "<<first<<"\nexample "<<largest
             <<" + "<<first-largest<<" = "<<first<<"\n";
}
