// reads points (cell units) from stdin, prints H_p(theta_i) (unscaled rho, normalized /96) for M midpoints
#include <stdio.h>
#include <stdlib.h>
#include <math.h>
#define N 96
double rho[N][N];
double ray(double px,double py,double c,double s){
  double tot=0; int i=(int)floor(px), j=(int)floor(py);
  int si = c>0?1:-1, sj = s>0?1:-1;
  double tx = fabs(c)<1e-15?1e30:((c>0? (i+1-px):(px-i))/fabs(c));
  double ty = fabs(s)<1e-15?1e30:((s>0? (j+1-py):(py-j))/fabs(s));
  double dx = fabs(c)<1e-15?1e30:1/fabs(c), dy=fabs(s)<1e-15?1e30:1/fabs(s);
  double t=0;
  while(i>=0&&i<N&&j>=0&&j<N){ double tn = tx<ty?tx:ty; tot += rho[i][j]*(tn-t); t=tn;
    if(tx<ty){ i+=si; tx+=dx;} else { j+=sj; ty+=dy;} }
  return tot;
}
int main(int argc,char**argv){
  FILE*f=fopen("v96_c98a_record.dat","r"); int n; if(fscanf(f,"%d",&n)!=1)return 1;
  for(int i=0;i<N;i++)for(int j=0;j<N;j++){int v; if(fscanf(f,"%d",&v)!=1)return 1; rho[i][j]=v/1e5;}
  int M=atoi(argv[1]); double px,py;
  while(scanf("%lf %lf",&px,&py)==2){
    // nudge off exact grid lines to avoid degenerate start cell
    for(int k=0;k<M;k++){ double th=M_PI*(k+0.5)/M; double c=cos(th),s=sin(th);
      printf("%.12g ",(ray(px,py,c,s)+ray(px,py,-c,-s))/N);} printf("\n");}
}
