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
void init(){
 for(int i=0;i<64;i++){
 U a=adj[i]=around(bit(i));
 while(a){int j=take(a),x=2*(j%8)-i%8,y=2*(j/8)-i/8;
 if(unsigned(x)<8&&unsigned(y)<8)dest[i][j]=bit(8*y+x);}
 }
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
 if constexpr(D>=3){
 U candidates=blue?first:free&around(s.r);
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
template<int D>void run(){
 auto start=chrono::steady_clock::now();
 U total=0;int wins=0;
 #pragma omp parallel for schedule(dynamic) reduction(+:total,wins)
 for(int j=0;j<10;j++){
 int i=array<int,10>{0,1,2,3,9,10,11,18,19,27}[j];
 table.resize(1<<22);nodes=1;bool w=search<D-1>({bit(i),0});total+=nodes;wins+=w;
 #pragma omp critical
 cout<<D<<" opening "<<i<<" forced "<<w<<" visits "<<nodes<<endl;
 }
 cout<<"depth "<<D<<" winning classes "<<wins<<" visits "<<total<<" seconds "<<chrono::duration<double>(chrono::steady_clock::now()-start).count()<<endl;
}
#ifndef DEFENSE_REPLAY
int main(int argc,char** argv){
 init();test();
 int limit=argc==2?stoi(argv[1]):11;
 if(limit!=7&&limit!=9&&limit!=11&&limit!=13)throw invalid_argument("Expected 7, 9, 11 or 13");
 run<7>();
 if(limit>=9) run<9>();
 if(limit>=11) run<11>();
 if(limit>=13) run<13>();
}
#endif
