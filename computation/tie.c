#include <stdio.h>
#include <stdlib.h>
static int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
int main(){long t=0,bad=0;static int job[4096];static char fr[4096];
 for(int D=3;D<=130;D++)for(int p=1;2*p<D;p++)for(int q=1;q<D-p;q++){int r=D-p-q;int nj=0;for(int s=1;s<=D;s++)fr[s]=1;
  #define W(n,p) (int)(((long)(2*(n)-1)*D)/(2*(p))+1)
  for(int n=1;n<=p;n++)fr[W(n,p)]=0;for(int n=1;n<=q;n++)job[nj++]=W(n,q);for(int n=1;n<=r;n++)job[nj++]=W(n,r);
  qsort(job,nj,sizeof(int),cmp);int k=0,ok=1;for(int s=1;s<=D;s++)if(fr[s]&&abs(job[k++]-s)>1)ok=0;t++;bad+=!ok;}
 printf("other tie rule floor(x)+1, alpha<1/2: triples=%ld failures=%ld\n",t,bad);}
