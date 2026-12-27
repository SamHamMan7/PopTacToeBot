// Build a Red defense stream for nine plies and replay with the original engine.
#define DEFENSE_REPLAY
#include "beginner.cpp"
// Each ongoing Red node consumes one byte. Blue children are in row-major order.
template<int D> void emitDefense(Board s,ostream& out){
 U a=~(s.b|s.r);
 if constexpr(D%2==0){
 U first=a&around(s.b);
 for(U choices:{first,a^first})while(choices){
 int i=take(choices);Board t=moveAt(s,i,false);
 if(line(t.r)||(!line(t.b)&&!search<D-1>(t))){
 out.put(char(i));
 if(!line(t.r))emitDefense<D-1>(t,out);
 return;
 }}
 throw runtime_error("No defense");
 }else while(a){
 Board t=moveAt(s,take(a),true);
 if(line(t.r))continue;
 if(line(t.b))throw runtime_error("Blue win");
 if constexpr(D>1)emitDefense<D-1>(t,out);
 }
}
void verify(const GameState& g,int d,istream& in){
 auto o=g.terminal_outcome();
 if(o==Outcome::BlueWin)throw runtime_error("Blue wins");
 if(!d||o!=Outcome::Ongoing)return;
 int target=d%2?-1:in.get();
 bool any=false;
 for(auto m:g.get_legal_moves()){
 if(d%2==0&&target!=m.to)continue;
 any=true;GameState t=g;t.apply_move(m);
 verify(t,d-1,in);
 }
 if(!any)throw runtime_error("Missing move");
}
int main(int argc,char**argv){
 init();table.resize(1<<22);
 bool check=argc==2&&string(argv[1])=="check";
 for(int i:{0,1,2,3,9,10,11,18,19,27}){
 string path="defense9-"+to_string(i)+".bin";
 if(check){
 ifstream in(path,ios::binary);GameState g;
 g.apply_move({MoveKind::PlaceFromBin,Move::no_square,uint8_t(i)});
 verify(g,8,in);
 if(in.peek()!=EOF||in.bad())throw runtime_error("Stream error");
 }else{
 ofstream out(path,ios::binary);emitDefense<8>({bit(i),0},out);
 out.close();if(!out)throw runtime_error("Write error");
 }
 cout<<(check?"verified ":"generated ")<<path<<endl;
 }}
