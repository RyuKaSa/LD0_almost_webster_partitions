// Webster sequence of density p/D: w(n) = ceil((2n-1) D / (2p)), n >= 1.
// Question: partition of {1,2,...} into the exact W_p and two sequences with n-th terms within 1 of W_q, W_r (p+q+r = D).
// One period [1..D] is enough: W_p, W_q, W_r have exactly p, q, r terms in [1..D] and repeat with period D.
// Test 1 (independent): maximum bipartite matching (augmenting paths), jobs -> free slots, windows [w-1, w+1].
//         (a) inside one period, (b) inside 3 periods, to see that crossing the period border does not help.
// Test 2: rule "k-th job in order of ideal position goes to the k-th free slot".
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#define MX 4096
static int job[MX], nj, isfree[MX], ms[MX], vis[MX], stampv;
static int H, E;
static int aug(int j){ for(int s=job[j]-E;s<=job[j]+E;s++){ if(s<1||s>H||!isfree[s]||vis[s]==stampv)continue; vis[s]=stampv; if(ms[s]<0||aug(ms[s])){ms[s]=j;return 1;} } return 0; }
static int cmp(const void*a,const void*b){return *(int*)a-*(int*)b;}
static int w(int n,int D,int p){ return (int)(((long)(2*n-1)*D + 2*p-1)/(2*p)); }
int main(int c,char**v){
  int DM=atoi(v[1]); E=1; long tot=0,ok1=0,mism=0, hyp=0,hypok=0, le=0,leok=0, gt=0,gtok=0; int shown=0;
  for(int D=3;D<=DM;D++)for(int p=1;p<=D-2;p++)for(int q=1;q<=D-p-1;q++){ int r=D-p-q; if(q>r)continue;
    int res[2];
    for(int t=0;t<2;t++){ int per=t?3:1; H=per*D; for(int s=1;s<=H;s++){isfree[s]=1;ms[s]=-1;} memset(vis,0,sizeof(int)*(H+1)); stampv=0;
      for(int n=1;n<=per*p;n++)isfree[w(n,D,p)]=0; nj=0; for(int n=1;n<=per*q;n++)job[nj++]=w(n,D,q); for(int n=1;n<=per*r;n++)job[nj++]=w(n,D,r);
      int m=0; for(int j=0;j<nj;j++){stampv++; if(aug(j))m++; else break;} res[t]=(m==nj);
      if(t==0){ qsort(job,nj,sizeof(int),cmp); int k=0,good=1; for(int s=1;s<=H;s++)if(isfree[s]){ if(abs(job[k]-s)>1)good=0; k++; } if(k!=nj)good=0; if(good!=res[0])mism++; } }
    if(res[0]!=res[1])mism++;
    tot++; ok1+=res[0];
    int h=(2*q<D && p<r)||(2*r<D && p<q); hyp+=h; hypok+=h&&res[0];
    if(2*p<=D){le++;leok+=res[0]; if(!res[0]&&shown++<5)printf("FAIL alpha<=1/2: %d %d %d / %d\n",p,q,r,D);}
    else {gt++;gtok+=res[0];}
  }
  printf("D<=%d triples=%ld ok=%ld mismatches(rule vs matching, 1 vs 3 periods)=%ld\n",DM,tot,ok1,mism);
  printf("paper hypotheses (beta<1/2, alpha<gamma): %ld, ok %ld\nalpha<=1/2: %ld, ok %ld\nalpha>1/2: %ld, ok %ld\n",hyp,hypok,le,leok,gt,gtok);
}
