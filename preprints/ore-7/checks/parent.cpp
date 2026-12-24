// GNU C++17. Independent tests of local lists, not used in the proof.
#include <bits/stdc++.h>
using namespace std;
const string pal[2][4]={{"pbc","aqe","dst","guv"},{"pad","bqg","csu","etv"}};
const string order="pabqstuvegcd", ordinary[]={"cesv","dgut"};
int bit(char x){return 1<<order.find(x);}
int bits(string s){int a=0;for(char c:s)a|=bit(c);return a;}
int full=4095, W=bits("qegstuv");
using V=vector<int>;
using word=array<int,9>;
using spoke=array<char,9>;
V stars[2][2][4][128];
void init(){
 for(int k:{0,1})for(int z:{0,1})for(int j=0;j<4;j++)
 for(char a:pal[k][0])for(char b:pal[k][1])for(char c:pal[k][2])for(char d:pal[k][3]){
    if((!z||j!=1)&&a!=ordinary[k][0])continue;
    if((z||j!=0)&&b!=ordinary[k][1])continue;
    string h={a,b,c,d};
    stars[k][z][j][int(h[j])].push_back(bits(h));
 }
}
char cross(int k,int j,int target){
 for(auto x:pal[k][j])if(bit(x)&bits(pal[1-k][target]))return x;
 abort();
}
spoke make(const word& l){
 spoke t{};
 for(int i=1;i<=8;i++)t[i]=ordinary[i%2][l[i]];
 for(int i=1;i<8;i++)assert(t[i]!=t[i+1]);
 return t;
}
using R=array<int,12>;  // first color -> mask of possible second colors
bool sub(const R&a,const R&b){
 for(int i=0;i<12;i++)if(a[i]&~b[i])return false;
 return true;
}
void keep(vector<R>&v,const R&r){
 for(auto&x:v)if(sub(x,r))return;
 v.erase(remove_if(v.begin(),v.end(),[&](const R&x){return sub(r,x);}),v.end());
 v.push_back(r);
}
R add(const R&r,int mask){
 R u{};
 for(int a=0;a<12;a++)for(int m=r[a];m;m&=m-1){
    int b=__builtin_ctz(m);
    u[b]|=mask&~((1<<a)|(1<<b));
 }
 return u;
}
const V& at(const word&l,const spoke&t,int i){
 auto& v=stars[i%2][i%3==0][l[i]][int(t[i])];
 assert(!v.empty());
 return v;
}
// Fix p on edges 2,5,8 and use complete lists at the four middle edges around 5.
bool path(const word&l,const spoke&t){
 vector<vector<R>> sets(at(l,t,1).size());
 R initR{};initR[10]=bit('a'); // initial dummy c is already excluded by S2
 for(auto&v:sets)v.push_back(initR);
 for(int i=2;i<=8;i++){
    auto&pre=at(l,t,i-1);auto&cur=at(l,t,i);
    vector<vector<R>> next(cur.size());
    int base=(i==2||i==5||i==8)?bit('p'):full;
    if(i>2)base&=~bit(t[i-2]);
    if(i<8)base&=~bit(t[i+1]);
    for(int j=0;j<int(cur.size());j++)
     for(int k=0;k<int(pre.size());k++)
      for(auto&r:sets[k])keep(next[j],add(r,base&~(cur[j]|pre[k])));
    sets.swap(next);
 }
 for(auto&v:sets)for(auto&r:v)if(add(r,bit('b'))==R{})return false;
 return true;
}
// On a six-cycle the two p positions are fixed. For each half take
// the complete relation of possibilities for its other two edges.
vector<R> half(const word&l,const spoke&t,int i){
 vector<R> v;
 for(int L:at(l,t,i-1))for(int M:at(l,t,i))for(int N:at(l,t,i+1)){
    int A=full&~(L|M|bit(t[i-2])|bit(t[i+1])|bit('p'));
    int B=full&~(M|N|bit(t[i-1])|bit(t[i+2])|bit('p'));
    R r{};
    for(;A;A&=A-1)r[__builtin_ctz(A)]=B&~(A&-A);
    keep(v,r);
 }
 return v;
}
bool compatible(const R&a,const R&b){
 for(int x=0;x<12;x++)for(int y=0;y<12;y++)
   if((a[x]&~(1<<y))&&(b[y]&~(1<<x)))return true;
 return false;
}

// Test the specific words too. For the joint facing edges 4,6 only,
// an ambiguous half (at least two options in W) is always safe.
// Record every star choice forcing a single option at this joint.
// Check the two extra options outside W from Section 4.
using Forced=array<int,3>; // color, alternate arm, extra zero color
using Key=array<int,6>;
map<Key,set<Forced>> memo;
const set<Forced>& forced(const word& l,const spoke& t,int k){
 // k=0 left, 1 right, scan inward in either case
 int u=k?8:1,v=k?7:2,i=k?6:3,j=k?5:4,r=k?4:5;
 Key key={k,t[u],t[v],t[i],t[j],t[r]};
 if(memo.count(key))return memo.at(key);
 auto& out=memo[key];
 for(int a:at(l,t,v))for(int b:at(l,t,i))for(int c:at(l,t,j)){
    int L=full&~(a|b|bit(t[u])|bit(t[j]));
    int R=full&~(b|c|bit(t[v])|bit(t[r]));
    int common=bit("ba"[k]),alt=bit("ab"[k]);
    assert((L&R&common)!=0);
    int K=(L|R)&W;
    assert(K);
    if((L&W)||__builtin_popcount(K)>1)continue;
    out.insert({K,bool(R&alt),bool(L&bit("dc"[k]))});
 }
 return out;
}
long long nAlt=0,nExtra=0;
void prescribed(const word&l,const spoke&t){
 const auto& left=forced(l,t,0);const auto&right=forced(l,t,1);
 for(auto a:left)for(auto b:right)if(a[0]==b[0]){
    if(a[1]||(a[0]==bit('q')&&b[1]))nAlt++;
    else{
      assert(a[0]!=bit('q')&&a[2]);
      nExtra++;
    }
 }
}
void joint(){
 int paths=0,cycles=0;
 for(int code=0;code<65536;code++){
    word l{};for(int i=1;i<=8;i++)l[i]=(code>>(2*i-2))&3;
    if(l[4]==1&&l[5]==1)continue;
    if(!(l[1]>=2&&l[1]==l[5])&&!(l[4]>=2&&l[4]==l[8])){
       auto t=make(l);assert(path(l,t));prescribed(l,t);paths++;
    }
    if(l[7]!=l[1]||l[8]!=l[2]||(l[1]==1&&l[2]==1))continue;
    if((l[1]==l[5]&&l[1]>=2)||(l[2]==l[4]&&l[2]>=2))continue;
    auto t=make(l);auto A=half(l,t,3),B=half(l,t,6);
    for(auto&a:A)for(auto&b:B)assert(compatible(a,b));
    prescribed(l,t);
    word rev{};
    for(int h=1;h<=8;h++)rev[h]=l[1+(11-h)%6];
    auto tr=make(rev);
    for(int h=1;h<=8;h++)assert(tr[h]==t[1+(11-h)%6]);
    prescribed(rev,tr);
    cycles++;
 }
 cout<<"path 9 words "<<paths<<" cycle 6 words "<<cycles<<" alternate "<<nAlt<<" extra "<<nExtra<<endl;
}
struct Record{int mask,j;char t;};
vector<Record> records(int side,int center){
 vector<Record> v;
 for(int j=0;j<4;j++){
  char t=ordinary[side][j];
  for(int a:stars[side][center][j][int(t)])v.push_back({a,j,t});
 }
 return v;
}
void gaps(){
 for(int k:{0,1}){
   auto O=records(k,0),C=records(k^1,1),D=records(k,1);
   long long n=0,m=0,both=0;
   for(int u=0;u<4;u++)for(int v=0;v<4;v++){
    char x=ordinary[k^1][u],y=ordinary[k^1][v];
    if(u!=v||u<2){
      for(auto a:O)for(auto b:C)for(auto c:O){
        int left=W&~(a.mask|b.mask|bit(x)|bit(c.t));
        int right=W&~(b.mask|c.mask|bit(y)|bit(a.t));
        assert(left|right);n++;
      }
      int extra=full&~(bits("pq")|bit("ba"[k]));
      for(auto a:C)for(auto b:D)for(auto c:C){
        int left=extra&~(a.mask|b.mask|bit(ordinary[k][u])|bit(c.t));
        int right=extra&~(b.mask|c.mask|bit(ordinary[k][v])|bit(a.t));
        assert(left|right);m++;
      }
    }
    for(auto a:O)for(auto b:C)for(auto c:O){
       char l=u>=2&&!a.j?cross(k^1,u,2):x;
       char r=v>=2&&!c.j?cross(k^1,v,3):y;
       int left=W&~(a.mask|b.mask|bit(l)|bit(c.t));
       int right=W&~(b.mask|c.mask|bit(r)|bit(a.t));
       assert(left|right);both++;
    }
   }
   cout<<"side "<<k<<" gap 3 "<<n<<" gap 5 "<<m<<" unrestricted outer labels "<<both<<endl;
 }
}
int main(){init();gaps();joint();}
