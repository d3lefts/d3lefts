// aut.c -- exact checker and single-word-addition search for 15-bit state automata
// for the 3-sunflower-free capacity (row 49a), in the Kirschenman / Du framework.
// Usage: aut check FILE
//        aut scan FILE            (count addable single words per edge)
//        aut greedy FILE OUT [seed] (greedily add words, write OUT)
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdint.h>
#include <math.h>

#define B 15
#define NW (1<<B)
#define MASK (NW-1)
#define T3 14348907u  /* 3^15 */
#define MS 24

int n;
unsigned char R[MS][MS][MS];
int cnt[MS][MS];
int *W[MS][MS];
uint32_t *T[MS][MS];      /* ternary bitset tables */
uint32_t P1[NW];

static void die(const char*m){fprintf(stderr,"%s\n",m);exit(1);}

void read_aut(const char*f){
  FILE*fp=fopen(f,"r"); if(!fp) die("open");
  int na; if(fscanf(fp,"%d %d",&n,&na)!=2) die("hdr"); if(n>MS) die("too many states");
  memset(R,0,sizeof R);
  for(int t=0;t<na;t++){int i,j,k; if(fscanf(fp,"%d %d %d",&i,&j,&k)!=3) die("R"); R[i][j][k]=1;}
  int ne; if(fscanf(fp,"%d",&ne)!=1) die("ne");
  memset(cnt,0,sizeof cnt);
  for(int e=0;e<ne;e++){int i,a,c; if(fscanf(fp,"%d %d %d",&i,&a,&c)!=3) die("E");
    W[i][a]=malloc(sizeof(int)*(NW)); cnt[i][a]=c;
    for(int t=0;t<c;t++){ if(fscanf(fp,"%d",&W[i][a][t])!=1) die("w"); if(W[i][a][t]<0||W[i][a][t]>MASK) die("range");}}
  fclose(fp);
}
void write_aut(const char*f){
  FILE*fp=fopen(f,"w"); int na=0;
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) na+=R[i][j][k];
  fprintf(fp,"%d\n%d\n",n,na);
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) if(R[i][j][k]) fprintf(fp,"%d %d %d\n",i,j,k);
  int ne=0; for(int i=0;i<n;i++)for(int a=0;a<n;a++) if(cnt[i][a]) ne++;
  fprintf(fp,"%d\n",ne);
  for(int i=0;i<n;i++)for(int a=0;a<n;a++) if(cnt[i][a]){
    fprintf(fp,"%d %d %d",i,a,cnt[i][a]); for(int t=0;t<cnt[i][a];t++) fprintf(fp," %d",W[i][a][t]); fprintf(fp,"\n");}
  fclose(fp);
}

static unsigned char *buf;
void build_T(int i,int a){
  if(!buf) buf=malloc(T3);
  memset(buf,0,T3);
  for(int t=0;t<cnt[i][a];t++) buf[P1[W[i][a][t]]]=1;
  uint32_t s=1;
  for(int p=0;p<B;p++){
    uint32_t blk=3*s;
    for(uint32_t base=0;base<T3;base+=blk)
      for(uint32_t lo=0;lo<s;lo++){ uint32_t q=base+lo; buf[q+2*s]=buf[q]|buf[q+s]; }
    s*=3;
  }
  if(!T[i][a]) T[i][a]=malloc(((T3+31)/32)*4);
  memset(T[i][a],0,((T3+31)/32)*4);
  for(uint32_t t=0;t<T3;t++) if(buf[t]) T[i][a][t>>5]|=1u<<(t&31);
}
static inline int query(uint32_t*Tz,int x,int y){
  uint32_t idx=P1[x&y]+2*P1[(~(x|y))&MASK];
  return (Tz[idx>>5]>>(idx&31))&1;
}
static inline int viol(int i,int a,int j,int b,int k,int c){
  if(!R[i][j][k]) return 0;
  if(i==j&&j==k&&a==b&&b==c) return 2; /* same edge: needs strongness */
  if(!R[a][b][c]) return 1;
  if(a==b&&b==c&&!(i==j&&j==k)) return 1;
  return 0;
}
int compat3(int x,int y,int z){ int two=(x&y&~z)|(x&~y&z)|(~x&y&z); return (two&MASK)==0; }

long check_all(int verbose){
  long bad=0; int E[MS*MS][2],ne=0;
  for(int i=0;i<n;i++)for(int a=0;a<n;a++) if(cnt[i][a]){E[ne][0]=i;E[ne][1]=a;ne++;}
  /* symmetry and diag */
  for(int i=0;i<n;i++) if(!R[i][i][i]){ if(verbose) printf("diag fail %d\n",i); bad++; }
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++)
    if(R[i][j][k]!=R[j][i][k]||R[i][j][k]!=R[i][k][j]){ bad++; }
  /* same-edge strongness: antichain + no x!=y with compat z */
  for(int e=0;e<ne;e++){int i=E[e][0],a=E[e][1]; int*w=W[i][a],c=cnt[i][a];
    for(int s=0;s<c;s++)for(int t=0;t<c;t++){
      if(s!=t && (w[s]&w[t])==w[s]){ bad++; if(verbose) printf("not antichain %d %d\n",i,a);}
      if(s<t && query(T[i][a],w[s],w[t])) { /* find z */
        for(int u=0;u<c;u++) if(compat3(w[s],w[t],w[u])){ bad++; if(verbose) printf("strong fail %d %d\n",i,a); break; } }
    }}
  long triples=0;
  for(int e1=0;e1<ne;e1++)for(int e2=e1;e2<ne;e2++)for(int e3=e2;e3<ne;e3++){
    int i=E[e1][0],a=E[e1][1],j=E[e2][0],b=E[e2][1],k=E[e3][0],c=E[e3][1];
    int v=viol(i,a,j,b,k,c); if(v!=1) continue;
    triples++;
    int*X=W[i][a],*Y=W[j][b]; int cx=cnt[i][a],cy=cnt[j][b];
    for(int s=0;s<cx;s++)for(int t=0;t<cy;t++) if(query(T[k][c],X[s],Y[t])){ bad++; if(verbose&&bad<20) printf("viol (%d,%d)(%d,%d)(%d,%d) %d %d\n",i,a,j,b,k,c,X[s],Y[t]); goto next; }
    next:;
  }
  if(verbose) printf("checked %ld violating-class edge triples, %d edges\n",triples,ne);
  return bad;
}


int reach_closure(unsigned char Rc[MS][MS][MS], int verbose){
  memset(Rc,0,MS*MS*MS);
  int q[MS*MS*MS][3],qh=0,qt=0;
  #define PUSH(a,b,c) do{ int A_=a,B_=b,C_=c; if(!Rc[A_][B_][C_]){ int p[6][3]={{A_,B_,C_},{A_,C_,B_},{B_,A_,C_},{B_,C_,A_},{C_,A_,B_},{C_,B_,A_}}; for(int z=0;z<6;z++) Rc[p[z][0]][p[z][1]][p[z][2]]=1; q[qt][0]=A_;q[qt][1]=B_;q[qt][2]=C_;qt++; } }while(0)
  PUSH(0,0,0); PUSH(1,1,1); PUSH(0,0,1);
  for(int i=0;i<n;i++) PUSH(i,i,i);
  while(qh<qt){ int i=q[qh][0],j=q[qh][1],k=q[qh][2]; qh++;
    for(int a=0;a<n;a++) if(cnt[i][a]) for(int b=0;b<n;b++) if(cnt[j][b]) for(int c=0;c<n;c++) if(cnt[k][c]){
      if(Rc[a][b][c]) continue;
      int*X=W[i][a],*Y=W[j][b]; int found=0;
      for(int s=0;s<cnt[i][a]&&!found;s++)for(int t=0;t<cnt[j][b];t++) if(query(T[k][c],X[s],Y[t])){found=1;break;}
      if(found) PUSH(a,b,c);
    }}
  int num=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) num+=Rc[i][j][k];
  return num;
}

/* Perron vectors (double) */
double rho_d(double*u,double*v){
  double x[MS],y[MS]; for(int i=0;i<n;i++){x[i]=1;y[i]=1;}
  double r=0;
  for(int it=0;it<20000;it++){
    double nx[MS]={0},ny[MS]={0},s=0,s2=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++){nx[i]+=cnt[i][j]*x[j]+ (i==j?x[j]:0); ny[j]+=cnt[i][j]*y[i]+(i==j?y[i]:0);} /* shift by I for aperiodicity */
    for(int i=0;i<n;i++){s+=nx[i];s2+=ny[i];}
    for(int i=0;i<n;i++){x[i]=nx[i]/s;y[i]=ny[i]/s2;}
    r=s-1; /* since x normalized to sum 1 */
  }
  if(u)for(int i=0;i<n;i++)u[i]=y[i]; if(v)for(int i=0;i<n;i++)v[i]=x[i];
  return r;
}

uint32_t *Bc[MS*MS][MS*MS];
uint32_t* getB(int e,int f){ /* e=(j*n+b), f=(k*n+c), e<=f */
  if(Bc[e][f]) return Bc[e][f];
  int j=e/n,b=e%n,k=f/n,c=f%n;
  uint32_t*bs=calloc(NW/32,4);
  int *Y,cy; uint32_t*Tz;
  if(cnt[j][b]<=cnt[k][c]){Y=W[j][b];cy=cnt[j][b];Tz=T[k][c];} else {Y=W[k][c];cy=cnt[k][c];Tz=T[j][b];}
  for(int w=0;w<NW;w++){ for(int t=0;t<cy;t++) if(query(Tz,w,Y[t])){ bs[w>>5]|=1u<<(w&31); break; } }
  Bc[e][f]=bs; return bs;
}
void invalidate(int i,int a){ int e=i*n+a; for(int f=0;f<n*n;f++){ int x=e<f?e:f,y=e<f?f:e; if(Bc[x][y]){free(Bc[x][y]);Bc[x][y]=0;} } }


static int has_trans(int i,int a,int j,int b,int k,int c){
  int*X=W[i][a],*Y=W[j][b];
  for(int s=0;s<cnt[i][a];s++)for(int t=0;t<cnt[j][b];t++) if(query(T[k][c],X[s],Y[t])) return 1;
  return 0;
}
/* greatest valid relation containing nothing forbidden; returns count, -1 if infeasible */
int gfp(unsigned char Rg[MS][MS][MS]){
  for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) Rg[i][j][k]=1;
  #define SETS(A_,B_,C_,V) do{ int p[6][3]={{A_,B_,C_},{A_,C_,B_},{B_,A_,C_},{B_,C_,A_},{C_,A_,B_},{C_,B_,A_}}; for(int z=0;z<6;z++) Rg[p[z][0]][p[z][1]][p[z][2]]=V; }while(0)
  SETS(0,1,1,0);
  int changed=1;
  while(changed){ changed=0;
    for(int i=0;i<n;i++)for(int j=i;j<n;j++)for(int k=j;k<n;k++){ if(!Rg[i][j][k]) continue;
      int bad=0;
      for(int a=0;a<n&&!bad;a++) if(cnt[i][a]) for(int b=0;b<n&&!bad;b++) if(cnt[j][b]) for(int c=0;c<n&&!bad;c++) if(cnt[k][c]){
        int destbad = !Rg[a][b][c] || (a==b&&b==c&&!(i==j&&j==k));
        if(!destbad) continue;
        if(i==j&&j==k&&a==b&&b==c) continue; /* same edge, handled by strongness */
        if(has_trans(i,a,j,b,k,c)) bad=1;
      }
      if(bad){ if(i==j&&j==k) return -1; SETS(i,j,k,0); changed=1; }
    }
  }
  if(!Rg[0][0][0]||!Rg[0][0][1]||!Rg[1][1][1]) return -1;
  int num=0; for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++) num+=Rg[i][j][k];
  return num;
}
void clearB(){ for(int e=0;e<MS*MS;e++)for(int f=0;f<MS*MS;f++) if(Bc[e][f]){free(Bc[e][f]);Bc[e][f]=0;} }

int addable(int i,int a,uint32_t*out){ /* out: bitset of addable words */
  uint32_t bad[NW/32]; memset(bad,0,sizeof bad);
  for(int e=0;e<n*n;e++){int j=e/n,b=e%n; if(!cnt[j][b]) continue;
    for(int f=e;f<n*n;f++){int k=f/n,c=f%n; if(!cnt[k][c]) continue;
      int v=viol(i,a,j,b,k,c);
      if(!v) continue;
      uint32_t*bs=getB(e,f); for(int t=0;t<NW/32;t++) bad[t]|=bs[t];
    }}
  /* (w,w,z) */
  for(int k=0;k<n;k++)for(int c=0;c<n;c++) if(cnt[k][c] && viol(i,a,i,a,k,c)){
    for(int w=0;w<NW;w++) if(query(T[k][c],w,w)) bad[w>>5]|=1u<<(w&31);
  }
  for(int t=0;t<cnt[i][a];t++){int w=W[i][a][t]; bad[w>>5]|=1u<<(w&31);}
  int num=0; for(int w=0;w<NW;w++){ int ok=!((bad[w>>5]>>(w&31))&1); if(out){ if(ok) out[w>>5]|=1u<<(w&31); else out[w>>5]&=~(1u<<(w&31)); } num+=ok; }
  return num;
}


/* blocker enumeration for candidate x on edge (i,a); returns #blocking (edge,word) pairs found (capped) */
typedef struct { int j,b,y,k,c,z; } Blk;
int blockers(int i,int a,int x,Blk*out,int cap){
  int nb=0;
  for(int e=0;e<n*n;e++){int j=e/n,b=e%n; if(!cnt[j][b]) continue;
    for(int f=e;f<n*n;f++){int k=f/n,c=f%n; if(!cnt[k][c]) continue;
      if(!viol(i,a,j,b,k,c)) continue;
      uint32_t*bs=getB(e,f); if(!((bs[x>>5]>>(x&31))&1)) continue;
      for(int s=0;s<cnt[j][b];s++){ int y=W[j][b][s]; if(!query(T[k][c],x,y)) continue;
        for(int t=0;t<cnt[k][c];t++){ int z=W[k][c][t]; if(compat3(x,y,z)){ if(nb>=cap) return nb+1; out[nb++]=(Blk){j,b,y,k,c,z}; } } }
    }}
  for(int k=0;k<n;k++)for(int c=0;c<n;c++) if(cnt[k][c] && viol(i,a,i,a,k,c) && query(T[k][c],x,x)){
    for(int t=0;t<cnt[k][c];t++){ int z=W[k][c][t]; if((z&x)==x){ if(nb>=cap) return nb+1; out[nb++]=(Blk){i,a,-1,k,c,z}; } } }
  return nb;
}
int findw(int j,int b,int y){ for(int t=0;t<cnt[j][b];t++) if(W[j][b][t]==y) return t; return -1; }
void removew(int j,int b,int y){ int t=findw(j,b,y); if(t<0) return; W[j][b][t]=W[j][b][--cnt[j][b]]; if(cnt[j][b]) build_T(j,b); invalidate(j,b); }


/* greedy fill: add addable words by score until none; logs added (edge,word) into lg; returns count */
int fill(int lg[][3],int maxlg,double minval){
  int nl=0;
  for(;;){
    double u[MS],v[MS]; rho_d(u,v);
    double best=-1; int bi=-1,ba=-1;
    for(int i=0;i<n;i++)for(int a=0;a<n;a++){ double sc=u[i]*v[a]; if(sc<=best||sc<minval) continue; if(addable(i,a,0)){best=sc;bi=i;ba=a;} }
    if(bi<0||nl>=maxlg) return nl;
    static uint32_t ad[NW/32]; memset(ad,0,sizeof ad); int num=addable(bi,ba,ad);
    int pick=rand()%num,w=-1; for(int x=0;x<NW;x++) if((ad[x>>5]>>(x&31))&1){ if(pick--==0){w=x;break;} }
    if(!W[bi][ba]) W[bi][ba]=malloc(sizeof(int)*NW);
    W[bi][ba][cnt[bi][ba]++]=w; build_T(bi,ba); invalidate(bi,ba);
    lg[nl][0]=bi;lg[nl][1]=ba;lg[nl][2]=w; nl++;
  }
}
void addw(int i,int a,int w){ if(!W[i][a]) W[i][a]=malloc(sizeof(int)*NW); W[i][a][cnt[i][a]++]=w; build_T(i,a); invalidate(i,a); }

int main(int argc,char**argv){
  if(argc<3) die("usage");
  for(int m=0;m<NW;m++){uint32_t s=0,p=1; for(int b=0;b<B;b++){ if(m>>b&1) s+=p; p*=3;} P1[m]=s;}
  read_aut(argv[2]);
  for(int i=0;i<n;i++)for(int a=0;a<n;a++) if(cnt[i][a]) build_T(i,a);
  if(!strcmp(argv[1],"check")){
    long b=check_all(1); double r=rho_d(0,0);
    printf("violations %ld rho %.12f rate %.15f\n",b,r,pow(r,1.0/15)); return b!=0;
  }
  if(!strcmp(argv[1],"reach")){
    static unsigned char Rc[MS][MS][MS]; int num=reach_closure(Rc,1); int nr=0,extra=0,missing=0;
    for(int i=0;i<n;i++)for(int j=0;j<n;j++)for(int k=0;k<n;k++){ nr+=R[i][j][k]; if(R[i][j][k]&&!Rc[i][j][k]) extra++; if(!R[i][j][k]&&Rc[i][j][k]) missing++; }
    printf("closure %d ordered triples; R has %d; R-not-reached %d; reached-not-in-R %d\n",num,nr,extra,missing);
    if(argc>3){ memcpy(R,Rc,sizeof R); write_aut(argv[3]); }
    return 0;
  }
  if(!strcmp(argv[1],"gfp")){
    static unsigned char Rg[MS][MS][MS]; int num=gfp(Rg); printf("gfp %d\n",num);
    if(argc>3&&num>0){ memcpy(R,Rg,sizeof R); write_aut(argv[3]); }
    return 0;
  }
  if(!strcmp(argv[1],"scan")){
    double u[MS],v[MS]; double r=rho_d(u,v); printf("rho %.12f\n",r);
    for(int i=0;i<n;i++)for(int a=0;a<n;a++){ int num=addable(i,a,0); if(num) printf("edge %d->%d cnt %d addable %d score %.4g\n",i,a,cnt[i][a],num,u[i]*v[a]); }
    return 0;
  }
  if(!strcmp(argv[1],"bhist")){
    int i=atoi(argv[3]),a=atoi(argv[4]); static Blk bl[512]; int h[10]={0}; int best=1e9,bx=-1;
    for(int x=0;x<NW;x++){ if(findw(i,a,x)>=0) continue; int nb=blockers(i,a,x,bl,300);
      int bin= nb<=1?0: nb<=3?1: nb<=10?2: nb<=30?3: nb<=100?4: nb<=300?5:6; h[bin]++; if(nb<best){best=nb;bx=x;} }
    printf("edge %d->%d hist <=1:%d <=3:%d <=10:%d <=30:%d <=100:%d <=300:%d >300:%d best %d (x=%d)\n",i,a,h[0],h[1],h[2],h[3],h[4],h[5],h[6],best,bx);
    int nb=blockers(i,a,bx,bl,300); for(int t=0;t<nb&&t<40;t++) printf("  (%d->%d:%d, %d->%d:%d)\n",bl[t].j,bl[t].b,bl[t].y,bl[t].k,bl[t].c,bl[t].z);
    return 0; }
  if(!strcmp(argv[1],"swap")){
    int cap=argc>4?atoi(argv[4]):6; double minsc=argc>5?atof(argv[5]):1e-3;
    static Blk bl[64]; int did=0;
    for(int pass=0;pass<1;pass++){
    double u[MS],v[MS]; double r=rho_d(u,v); double uv=0; for(int q=0;q<n;q++) uv+=u[q]*v[q];
    double norm=u[0]*v[0]; /* express values relative to edge 0->0 */
    printf("rho %.10f\n",r);
    for(int i=0;i<n;i++)for(int a=0;a<n;a++){ double val=u[i]*v[a]; if(val<minsc*norm) continue;
      for(int x=0;x<NW;x++){ if(findw(i,a,x)>=0) continue;
        int nb=blockers(i,a,x,bl,cap); if(nb>cap) continue;
        /* greedy cover: for each blocking triple remove the lower-valued of its existing words */
        double cost=0; int rem[128][3],nr=0;
        for(int t=0;t<nb;t++){ /* already covered? */
          int cov=0; for(int q=0;q<nr;q++){ if((rem[q][0]==bl[t].j&&rem[q][1]==bl[t].b&&rem[q][2]==bl[t].y)||(rem[q][0]==bl[t].k&&rem[q][1]==bl[t].c&&rem[q][2]==bl[t].z)) cov=1; }
          if(cov) continue;
          double v1= bl[t].y<0?1e18:u[bl[t].j]*v[bl[t].b], v2=u[bl[t].k]*v[bl[t].c];
          if(v1<=v2){ rem[nr][0]=bl[t].j;rem[nr][1]=bl[t].b;rem[nr][2]=bl[t].y; cost+=v1; } else { rem[nr][0]=bl[t].k;rem[nr][1]=bl[t].c;rem[nr][2]=bl[t].z; cost+=v2; }
          nr++;
        }
        if(cost < val*0.999){
          printf("swap: add %d->%d %d (val %.4g) removing %d words cost %.4g:",i,a,x,val/norm,nr,cost/norm);
          for(int q=0;q<nr;q++){ printf(" %d->%d:%d",rem[q][0],rem[q][1],rem[q][2]); removew(rem[q][0],rem[q][1],rem[q][2]); }
          printf("\n");
          /* verify now addable */
          static uint32_t ad[NW/32]; memset(ad,0,sizeof ad); addable(i,a,ad);
          if((ad[x>>5]>>(x&31))&1){ if(!W[i][a]) W[i][a]=malloc(sizeof(int)*NW); W[i][a][cnt[i][a]++]=x; build_T(i,a); invalidate(i,a); did++; }
          else printf("  (not addable after removal?!)\n");
        }
      }}
    }
    long b=check_all(0); double r=rho_d(0,0); printf("swaps %d violations %ld rho %.10f rate %.15f\n",did,b,r,pow(r,1.0/15));
    write_aut(argv[3]); return 0;
  }
  if(!strcmp(argv[1],"kick")){
    /* kick OUT seed thresh : for each word on edges with value>=thresh*(u0v0), remove it, refill; keep if better */
    unsigned seed=atoi(argv[4]); srand(seed); double th=atof(argv[5]);
    double u[MS],v[MS]; double r0=rho_d(u,v); double norm=u[0]*v[0];
    int E2[MS*MS][2],ne2=0; for(int i=0;i<n;i++)for(int a=0;a<n;a++) if(cnt[i][a]&&u[i]*v[a]>=th*norm){E2[ne2][0]=i;E2[ne2][1]=a;ne2++;}
    printf("start rho %.10f, %d edges in scope\n",r0,ne2); fflush(stdout);
    static int lg[4096][3]; int acc=0;
    for(int q=0;q<ne2;q++){ int i=E2[q][0],a=E2[q][1];
      for(int t=0;t<cnt[i][a];t++){ int r=W[i][a][t];
        removew(i,a,r);
        int nl=fill(lg,4096,1e-9*norm);
        double r1=rho_d(0,0);
        if(r1>r0+1e-9){ r0=r1; acc++; printf("  accept: removed %d->%d:%d added %d words, rho %.10f rate %.15f\n",i,a,r,nl,r1,pow(r1,1.0/15)); fflush(stdout); write_aut(argv[3]); t=-1; }
        else { for(int z=nl-1;z>=0;z--) removew(lg[z][0],lg[z][1],lg[z][2]); addw(i,a,r); }
      }
    }
    long b=check_all(0); printf("kick done acc %d violations %ld rho %.10f rate %.15f\n",acc,b,r0,pow(r0,1.0/15));
    write_aut(argv[3]); return 0;
  }
  if(!strcmp(argv[1],"greedy")){
    unsigned seed=argc>4?atoi(argv[4]):1; srand(seed);
    for(int round=0;;round++){
      double u[MS],v[MS]; double r=rho_d(u,v);
      double best=-1; int bi=-1,ba=-1; static uint32_t ad[NW/32],bad2[NW/32];
      for(int i=0;i<n;i++)for(int a=0;a<n;a++){ if(u[i]*v[a]<=best) continue; int num=addable(i,a,0); if(num){best=u[i]*v[a];bi=i;ba=a;} }
      printf("round %d rho %.10f rate %.15f\n",round,r,pow(r,1.0/15)); fflush(stdout);
      if(bi<0) break;
      memset(ad,0,sizeof ad); int num=addable(bi,ba,ad);
      /* pick random addable */
      int pick=rand()%num, w=-1; for(int x=0;x<NW;x++) if((ad[x>>5]>>(x&31))&1){ if(pick--==0){w=x;break;} }
      if(!W[bi][ba]) W[bi][ba]=malloc(sizeof(int)*NW);
      W[bi][ba][cnt[bi][ba]++]=w; build_T(bi,ba); invalidate(bi,ba);
      printf("  add %d->%d word %d (had %d addable)\n",bi,ba,w,num);
      (void)bad2;
    }
    long b=check_all(1); printf("final violations %ld\n",b);
    write_aut(argv[3]); return 0;
  }
  return 0;
}
