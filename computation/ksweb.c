// k densities p[0..k-1]/D (sum D). (A) index x exact, the others within E; claim: possible when 2E(D-p[x]) > (k-2)D.
// (B) no exact index: claim E = floor(k/2) is always enough. Also report the least E that works (rule = optimal by exchange).
#include <stdio.h>
#include <stdlib.h>
static long w(long n,long D,long p){return ((2*n-1)*D+2*p-1)/(2*p);}
static int cmp(const void*a,const void*b){long x=*(long*)a,y=*(long*)b;return (x>y)-(x<y);}
static long job[100000];static char fr[100000];
static int need(int k,int*p,int D,int x){ // least E for one period
  int nj=0;for(int s=1;s<=D;s++)fr[s]=1; for(int i=0;i<k;i++)for(int n=1;n<=p[i];n++){long v=w(n,D,p[i]);if(i==x)fr[v]=0;else job[nj++]=v;}
  qsort(job,nj,sizeof(long),cmp);int q=0,E=0;for(int s=1;s<=D;s++)if(fr[s]){int d=abs((int)(job[q++]-s));if(d>E)E=d;} return E;}
int main(){ srand(7); long n=0,badA=0,badB=0; int tight[12]={0},maxB[12]={0}; long sharpA=0,slackA=0;
  for(long t=0;t<4000000;t++){int k=1+rand()%8;int D=k+rand()%(t%3?40:200);int p[8];int left=D-k;for(int i=0;i<k;i++)p[i]=1;while(left-->0)p[rand()%(t%2?k:(1+rand()%k))]++;
    int x=rand()%k; int e=need(k,p,D,x); long E=((long)(k-2)*D)/(2*(D-p[x])>0?2*(D-p[x]):1); if(D==p[x])E=0; else {E=0; while(2*E*(D-p[x])<=(long)(k-2)*D)E++;}
    if(e>E)badA++; else if(e==E)sharpA++; else slackA++;
    int f=need(k,p,D,-1); if(f>k/2)badB++; if(f>maxB[k])maxB[k]=f; n++; }
  printf("random tuples=%ld violations A=%ld (equal to bound %ld, below %ld) violations B=%ld\n",n,badA,sharpA,slackA,badB);
  for(int k=1;k<=8;k++)printf("k=%d max needed E without exact sequence=%d floor(k/2)=%d\n",k,maxB[k],k/2);
}
