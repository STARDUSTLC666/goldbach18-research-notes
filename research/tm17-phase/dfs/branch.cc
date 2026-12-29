#include <bits/stdc++.h>
using namespace std;
using UInt=uint32_t;
using Count=uint64_t;
constexpr UInt bit(int x){return UInt(1)<<x;}
constexpr UInt seg(int x,int end){return bit(end)-bit(x);}
enum {A,B,C,D,E,F,G,H,I,J,K,L,M,N,O,P,Q};
struct Move {int target,delta,write;};
Move table[34];
static Move decode(string s){if(s=="---")return {-1,0,0};return {s[2]-65,(s[1]=='R')?1:-1,s[0]-48};}
static string enc(Move a){if(a.target<0)return a.target==-1?"---":"???";string s="0LA";s[0]+=a.write;s[1]=(a.delta==1?'R':'L');s[2]+=a.target;return s;}
static string repr(){string out;for(int i=0;i<34;i++){if(i&&i%2==0)out+='_';out+=enc(table[i]);}return out;}
static Count pow69[7];
struct Visit {
    int h,s;
    UInt data;
    bool operator==(const Visit &b) const {return data==b.data && h==b.h && s==b.s;}
};
struct Task {
    int p,q,a;
    bool right;
    int width;
    Visit initial,goal;
    Task(int p,int q,int a,bool right=false):p(p),q(q),a(a),right(right){
        int gap=p+3,end=p+q+5;
        width=end+1;
        assert(width<=31);
        initial={(right?end:gap)-a,D,seg(2,gap)|seg(gap+1,end)};
        goal={gap-1,B,seg(2,4)|seg(gap,end)};
    }
};
vector<Task> tests;
struct Counters {Count visit=0,steps=0,dead=0,escape=0,cycle=0,won=0,hits=0,slow=0,cut=0;};
Counters stats[100];
Count printcap=100;

int path[100];
Count wins=0,best[100],explored[6];
void search(int k,Visit v,int time,int left,int factor){
    auto &test=tests[k];auto &stat=stats[k]; stat.visit++;
    Count weight=pow69[left]*factor;
    int step=0,len=1;
    Visit checkpoint=v;
    while(true){
        if(v==test.goal){
            stat.won+=weight;stat.hits++;stat.slow=max<Count>(stat.slow,time);
            path[k]=time;
            if(k+1==int(tests.size())){
                if(wins++<printcap){cout<<weight<<" "<<repr()<<" :";for(int i=0;i<=k;i++)cout<<" "<<path[i];cout<<endl;}
            }else search(k+1,tests[k+1].initial,0,left,factor);
            return;
        }
        UInt mask=bit(v.h);
        int tag=2*v.s+!!(v.data&mask);
        Move m=table[tag];
        if(m.target==-1){stat.dead+=weight;return;}
        if(m.target==-2){
            explored[left]++;
            stat.dead+=pow69[left-1]*factor;
            bool first=(left==5);assert(!first || tag==7);
            for(int t=0;t<17;t++){
                if(first && t==P)continue;
                int factor2=first && t==C ? 2:factor;
                for(int d:{-1,1})for(int w:{0,1}){
                    table[tag]={t,d,w};
                    search(k,v,time,left-1,factor2);
                }
            }
            table[tag]=m;
            return;
        }
        v.data=(m.write?v.data|mask:v.data&~mask);
        v.h+=m.delta;v.s=m.target;++time;++stat.steps;
        if(unsigned(v.h)>=unsigned(test.width)){stat.escape+=weight;return;}
        if(v==checkpoint){stat.cycle+=weight;return;}
        if(++step==len){checkpoint=v;step=0;len*=2;}
    }
}
int main(int argc,char **argv){
    string s;cin>>s;
    assert(s.size()==118);
    for(int i=0;i<34;i++)table[i]=decode(s.substr(i/2*7+i%2*3,3));
    for(int i:{4,5,7,30,31})table[i]={-2,0,0};
    pow69[0]=1;for(int i=1;i<=5;i++)pow69[i]=69*pow69[i-1];
    if(argc>1)printcap=atoll(argv[1]);
    tests={{6,2,1},{8,2,1},{10,2,1},{9,3,2}};
    if(argc>2)tests.resize(min<int>(atoi(argv[2]),tests.size()),Task(4,2,1));
    cerr<<repr()<<"\n";
    search(0,tests[0].initial,0,5,1);
    Count want=pow69[5];
    for(int i=0;i<(int)tests.size()&&want;i++){
        auto t=tests[i];auto v=stats[i];
        cerr<<"p "<<t.p<<" q "<<t.q<<" a "<<t.a<<" "<<(t.right?"R":"L")<<" weight "<<want<<" branches "<<v.visit<<" steps "<<v.steps<<" dead "<<v.dead<<" escape "<<v.escape<<" cycle "<<v.cycle<<" cut "<<v.cut<<" won "<<v.won<<" unique "<<v.hits<<" max "<<v.slow<<"\n";
        assert(v.dead+v.escape+v.cycle+v.cut+v.won==want);
        want=v.won;
    }
    cerr<<"DFS expanded by free count:";for(int i=5;i>=1;i--)cerr<<" "<<explored[i];cerr<<endl;
}
