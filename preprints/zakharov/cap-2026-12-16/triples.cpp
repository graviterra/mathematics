#define TABLES_ONLY
#include "projection.cpp"

int main() {
 load_file("valid.bin",ok);load_file("val.dat",val);
 int index=0,badcount;
 while(scanf("%d%d%d%d%d%d",&row[0],&row[1],&row[2],&row[3],&row[4],&badcount)==6){
   Slice bad[90];int n=0;
   for(int i=0;i<5;i++)for(int j=i+1;j<5;j++){
     int rem[3],count=0;
     for(int h=0;h<5;h++)if(h!=i&&h!=j)rem[count++]=row[h];
     Mask a[9]={};
     for(int h=0;h<45;h++)a[val[row[i]][h]*3+val[row[j]][h]]|=Mask(1)<<h;
     for(Mask m:a){
       Slice s{m,rem[0],rem[1],rem[2]};
       if(!valid(s,m))bad[n++]=s;
     }
   }
   if(n!=badcount)abort();
   if(n)sort(bad,bad+n,[](Slice a,Slice b){return popcount(a.a)<popcount(b.a);});
   int validsets=0;
   for(int i=0;i<43;i++)for(int j=i+1;j<44;j++)for(int k=j+1;k<45;k++){
     Mask del=(Mask(1)<<i)|(Mask(1)<<j)|(Mask(1)<<k);
     bool good=true;
     for(int h=0;h<n;h++){
       if(!(bad[h].a&del)||!valid(bad[h],bad[h].a&~del)){good=false;break;}
     }
     if(good){printf("%d %d %d %d\n", index,i,j,k);validsets++;}
   }
   if(!validsets)abort();
   index++;
 }
 fprintf(stderr,"frames %d\n",index);
}
