#include "pop_tac_toe_mcts.cpp"
#include <bit>
#include <chrono>
#include <fstream>
#include <iostream>
#include <random>
#include <string>
#include <algorithm>
using namespace std;
using namespace pop_tac_toe;
using U=uint64_t;
U adj[64],dest[64][64];
constexpr U L=0xfefefefefefefefeULL,R=0x7f7f7f7f7f7f7f7fULL;
U around(U x){
 U h=((x&L)>>1)|((x&R)<<1);
 return h|((x|h)<<8)|((x|h)>>8);
}
bool line(U x){
 U y=x&0x3f3f3f3f3f3f3f3fULL;
 return (y&(x>>1)&(x>>2))|(x&(x>>8)&(x>>16))|(y&(x>>9)&(x>>18))|((x&0xfcfcfcfcfcfcfcfcULL)&(x>>7)&(x>>14));
}
U bit(int i){return U(1)<<i;}
int take(U& x){int i=countr_zero(x);x&=x-1;return i;}
struct Board{U b,r;};
// Read all occupancy from the snapshot. A zero destination returns a checker to reserve.
inline Board moveAt(Board s,int i,bool blue){
 U all=s.b|s.r, a=all&adj[i];
 (blue?s.b:s.r)|=bit(i);
 while(a){
 int j=take(a);U d=dest[i][j];
 if(!(d&all)) ((s.b&bit(j))?s.b:s.r)^=bit(j)|d;
 }
 return s;
}

// A final line needs either two old pieces plus the target or three old
// pieces. Index every possible source set, ignoring blockers. The subsequent
// move simulation resolves blockers and simultaneous lines exactly.
U ways[64][64][64];
void record(int target,int a,int b,int c){
    int v[3]={a,b,c};
    sort(v,v+3);
    ways[v[0]][v[1]][v[2]] |= bit(target);
}
void indexLines(){
    for(int i=0;i<64;i++){
        int source[64];
        fill(source,source+64,-1);
        U neighbors=adj[i];
        while(neighbors){
            int j=take(neighbors);
            if(dest[i][j])source[countr_zero(dest[i][j])]=j;
        }
        for(int start=0;start<64;start++)for(int step:{1,7,8,9}){
            int end=start+2*step;
            if(end>=64||abs(end%8-start%8)>2)continue;
            int squares[]={start,start+step,end};
            for(int mask=0;mask<8;mask++){
                int v[3],n=0;bool valid=true;
                for(int k=0;k<3;k++){
                    int q=squares[k];
                    if(q==i)continue;
                    if(mask&(1<<k))q=source[q];
                    if(q<0){valid=false;break;}
                    v[n++]=q;
                }
                if(valid)record(i,v[0],v[1],n==2?max(v[0],v[1]):v[2]);
            }
        }
    }
}
inline U potential(U b){
    U out=0;
    while(b){
        int i=take(b);U tail=b;
        while(tail){
            int j=take(tail);
            const U* row=ways[i][j];
            // Pairs must be indexed with the larger source repeated.
            out|=row[j];
            U rest=tail;
            while(rest)out|=row[take(rest)];
        }
    }
    return out;
}
void init(){
 for(int i=0;i<64;i++){
 U a=adj[i]=around(bit(i));
 while(a){int j=take(a),x=2*(j%8)-i%8,y=2*(j/8)-i/8;
 if(unsigned(x)<8&&unsigned(y)<8)dest[i][j]=bit(8*y+x);}
 }
indexLines();
}
thread_local U nodes;
// Exact keys, private per worker. Collisions simply replace old results.
struct Entry { Board state; int depth; bool value; };
thread_local vector<Entry> table;
template<int D> bool expand(Board s);
template<int D> bool search(Board s){
 if constexpr(D<=2)return expand<D>(s);
 U h=(s.b*0x9e3779b97f4a7c15ULL)^rotl(s.r*0xbf58476d1ce4e5b9ULL,31);
 auto &e=table[h>>42];
 if(e.depth==D&&e.state.b==s.b&&e.state.r==s.r)return e.value;
 bool result=expand<D>(s);
 e={s,D,result};
 return result;
}
template<int D> bool expand(Board s){
 static_assert(D>=1 && D<=15); // Odd horizons end with Blue. No travel before turn 17.
 constexpr bool blue=D%2;
 U free=~(s.b|s.r);
 // A new Blue line needs a moved Blue checker or a neighbor of the placement.
 U first=free&around(s.b);
 if constexpr(D==1)first&=potential(s.b);
 if constexpr(D>=3){
 U candidates=(blue?first:free&around(s.r))&potential(blue?s.b:s.r);
 if(popcount(blue?s.b:s.r)>=2)while(candidates){
 Board t=moveAt(s,take(candidates),blue);++nodes;
 if(blue?(line(t.b)&&!line(t.r)):line(t.r))return blue;
 }
 }
 U rest=D==1?0:free^first;
 for(U a:{first,rest})while(a){
 int i=take(a);++nodes;
 Board t=moveAt(s,i,blue);
 bool w;
 if(line(t.r))w=false;
 else if(line(t.b))w=true;
 else if constexpr(D==1)w=false;
 else w=search<D-1>(t);
 if(w==blue)return blue;
 }
 return !blue;
}
void test(){
 mt19937 gen(42);int n=0;
 for(int k=0;k<20000;k++){
 GameState g;Board s{};
 for(int d=0;d<15;d++){
 auto v=g.get_legal_moves();auto m=v[gen()%v.size()];
 s=moveAt(s,m.to,d%2==0);g.apply_move(m);
 Board z{};
 for(int i=0;i<64;i++){
 if(g.board[i]==Player::Blue)z.b|=bit(i);
 if(g.board[i]==Player::Red)z.r|=bit(i);}
 Outcome o=line(s.b)?(line(s.r)?Outcome::Draw:Outcome::BlueWin):(line(s.r)?Outcome::RedWin:Outcome::Ongoing);
 if(s.b!=z.b||s.r!=z.r||g.terminal_outcome()!=o)abort();
 ++n;if(o!=Outcome::Ongoing)break;
 }}
 cout<<"checked "<<n<<endl;
}
constexpr array<int,10> openings={0,1,2,3,9,10,11,18,19,27};
template<int D>void run(int only=-1){
 auto start=chrono::steady_clock::now();
 U total=0;int wins=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:total,wins)
 for(int j=0;j<10;j++){
 int i=openings[j];
 if(only!=-1&&i!=only)continue;
 table.resize(1<<22);nodes=1;bool w=search<D-1>({bit(i),0});total+=nodes;wins+=w;
 #pragma omp critical
 cout<<D<<" opening "<<i<<" forced "<<w<<" visits "<<nodes<<endl;
 }
 cout<<"depth "<<D<<" classes tested "<<(only==-1?10:1)<<" winning classes "<<wins<<" visits "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}

void testFilter(){
 mt19937_64 rng(28);U count=0;
 for(int n=0;n<100000;n++){
 Board s{};U empty=~U(0);
 for(int i=0;i<14;i++){
 int j=rng()%64;while(!(empty&bit(j)))j=rng()%64;
 empty^=bit(j);(i%2?s.r:s.b)|=bit(j);
 }
 if(line(s.b)||line(s.r))continue;
 U mask=potential(s.b);
 while(empty){
 int i=take(empty);
 Board t=moveAt(s,i,true);
 if(line(t.b)&&!(mask&bit(i)))throw runtime_error("missed line");
 count++;
 }
 }
 cout<<"verified "<<count<<endl;
}

#ifndef DEFENSE_REPLAY
// g++ -O3 -std=c++20 -march=native -fopenmp beginner.cpp -o beginner
// ./beginner 13        checks all classes up to 13 turns
// ./beginner 13 27     checks only square 27 at depth 13
// ./beginner 15 0      checks only the corner at depth 15
int main(int argc,char** argv){
 init();test();testFilter();
 int limit=argc>=2?stoi(argv[1]):11;
 int only=argc==3?stoi(argv[2]):-1;
 if(argc>3||limit<7||limit>15||limit%2==0)
     throw invalid_argument("Expected odd depth 7 through 15 and optional representative");
 if(argc==3&&find(openings.begin(),openings.end(),only)==openings.end())
     throw invalid_argument("Expected a representative opening index");
 if(only==-1||limit==7)run<7>(only);
 if(limit==9||(only==-1&&limit>9))run<9>(only);
 if(limit==11||(only==-1&&limit>11))run<11>(only);
 if(limit==13||(only==-1&&limit>13))run<13>(only);
 if(limit==15)run<15>(only);
}
#endif
