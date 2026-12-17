#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <vector>
using Mask=uint64_t;
using namespace std;
#ifndef HOLES
#define HOLES 2
#endif
constexpr int K=363, NG=720;
uint8_t ok[1<<24], val[K][45], plusval[K][243];
uint16_t permu[NG][K];
vector<int> roots[K];
struct Plane {int n; Mask a[9];};
Plane sect[K][K];
struct Slice {Mask a; int u,v,w;};
struct Stats {long long step[6]={}; long long passed=0;};
Stats stats;
int row[5]; int spanrow[6][243];
bool canonical(int l){
 for(int j=0;j<l;j++) for(int g:roots[row[j]]) {
  auto *p=permu[g];
  for(int d=1;d<l;d++){
   int k=999;
   for(int h=0;h<l;h++){
    int a=p[row[h]];
    if(a>row[d-1])k=min(k,a);
   }
   if(k<row[d])return false;
   if(k>row[d])break;
  }
 }
 return true;
}
inline bool valid(Slice s,Mask a){
 unsigned bits=0;
 while(a){
  int i=countr_zero(a);a&=a-1;
  bits|=1U<<(9*val[s.u][i]+3*val[s.v][i]+val[s.w][i]);
 }
 return ok[bits>>3]&(1u<<(bits&7));
}
bool possible(const Slice *a,int n, int s,Mask gone, int left){
 while(s<n){
  Mask r=a[s].a&~gone;
  if(!valid(a[s],r)){
   if(!left)return false;
   for(Mask m=r;m;m&=m-1)if(possible(a,n,s,gone|(m&-m),left-1))return true;
   return false;
  }
  s++;
 }
 return true;
}
void check(){
 Slice a[90];int n=0;
 Mask seen=0;int need=0;
 for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
  int rem[3],count=0;
  for(int h=0;h<5;h++)if(h!=i&&h!=j)rem[count++]=row[h];
  const Plane &z=sect[row[i]][row[j]];
  for(int t=0;t<z.n;t++){
    Slice s{z.a[t],rem[0],rem[1],rem[2]};
    if(valid(s,s.a))continue;
    if(!(s.a&seen)){
     if(++need>HOLES)return;
     seen|=s.a;
    }
    a[n++]=s;
  }
 }
 if(possible(a,n,0,0,HOLES)){
   ++stats.passed;
   printf("%d %d %d %d %d %d\n",row[0],row[1],row[2],row[3],row[4],n);
 }
}
void search(int depth,int begin,int len){
 bool dependent[243]={};
 for(int j=0;j<len;j++)dependent[spanrow[depth][j]]=true;
 for(int i=begin;i<K;i++){
  if(dependent[plusval[i][0]])continue;
  row[depth]=i;
  if(!canonical(depth+1))continue;
  ++stats.step[depth+1];
  if(depth==4){check();continue;}
  for(int j=0;j<len;j++){
   int x=spanrow[depth][j], y=plusval[i][x];
   spanrow[depth+1][j]=x;
   spanrow[depth+1][j+len]=y;
   spanrow[depth+1][j+2*len]=plusval[i][y];
  }
  search(depth+1,i+1,3*len);
  if(depth==1){
   fprintf(stderr,"%d %d %lld %lld %lld %lld\n",row[0],i,stats.step[3],stats.step[4],stats.step[5],stats.passed);
   fflush(stdout);
  }
 }
}
template<typename T> void load_file(const char *filename,T& bytes){
 FILE *f=fopen(filename,"rb"); if(!f||fread(&bytes,sizeof bytes,1,f)!=1||fgetc(f)!=EOF)abort();fclose(f);
}
#ifndef TABLES_ONLY
int main(){
 load_file("valid.bin",ok);load_file("val.dat",val);load_file("plus.dat",plusval);load_file("perm.dat",permu);
 for(int i=0;i<K;i++)for(int j=i+1;j<K;j++){
  Mask a[9]={};
  for(int h=0;h<45;h++)a[val[i][h]*3+val[j][h]]|=Mask(1)<<h;
  auto &z=sect[i][j];
  for(auto r:a)if(popcount(r)>=4)z.a[z.n++]=r;
  sort(z.a,z.a+z.n,[](Mask x,Mask y){return popcount(x)>popcount(y);});
 }
 for(int r:{0,90,135,225,297,333,353}){
  row[0]=r;
  for(int j=0;j<K;j++){
   roots[j].clear();
   for(int g=0;g<NG;g++)if(permu[g][j]==r)roots[j].push_back(g);
  }
  spanrow[1][1]=plusval[r][0];spanrow[1][2]=plusval[r][spanrow[1][1]];
  search(1,r+1,3);
 }
}
#endif
