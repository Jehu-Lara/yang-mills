// La descomposicion por sectores de SEMILLA_4D.md, seccion 4, en un modelo que se resuelve exacto: gauge Z2 en 2^4.
// Ahi los Lemas 3 y 4 son triviales (B_n = 1) y todas las integrales se conocen, asi que se prueba la estructura:
// conteos de estados con E = 2 y 4, factores 48, 2(12,6), 2u^6[...], 4(1,2,1), 8u^6, y que W <= Y en cada torsion.
#include <bits/stdc++.h>
using namespace std; const int n=24; const size_t N=1u<<n; typedef vector<double> V;
void H(V&a){ for(int i=0;i<n;i++){ size_t h=size_t(1)<<i; for(size_t b=0;b<N;b+=2*h) for(size_t k=b;k<b+h;k++){double x=a[k],y=a[k+h];a[k]=x+y;a[k+h]=x-y;} } }
int E(int x,int j){return 1<<(3*x+j);} int par(size_t s,int m){return __builtin_popcountll(s&m)&1;}
int main(){ int pl[3][2]={{0,1},{0,2},{1,2}},cr[3]={0,0,0},dv[8]; for(int x=0;x<8;x++){dv[x]=0;for(int j=0;j<3;j++){dv[x]^=E(x,j)^E(x^(1<<j),j); if(x>>j&1)cr[j]|=E(x,j);}}
  vector<int> C[8]; for(size_t s=0;s<N;s++){ bool ok=true; for(int x=0;x<8&&ok;x++) ok=!par(s,dv[x]); if(ok) C[par(s,cr[0])|par(s,cr[1])<<1|par(s,cr[2])<<2].push_back(s); }
  set<int> P; for(int x=0;x<8;x++)for(auto&q:pl) P.insert(E(x,q[0])^E(x^(1<<q[0]),q[1])^E(x^(1<<q[1]),q[0])^E(x,q[1]));
  vector<int> rec[3]; for(int j=0;j<3;j++) for(int x=0;x<8;x++) if(!(x>>j&1)) rec[j].push_back(E(x,j)|E(x|1<<j,j));
  int n4=0,o4=0; for(int s:C[0]) if(__builtin_popcount(s)==4){ if(P.count(s)) n4++; else o4++; } int n2=0; for(int s:C[1]) n2+=__builtin_popcount(s)==2;
  printf("estados neutros %zu; con E=4: %d plaquetas y %d pares de rectas; con un flujo y E=2: %d rectas\n",C[0].size(),n4,o4,n2); bool bien=n4==24&&o4==18&&n2==4;
  for(double u:{.1,.157337,.2}) for(int m=0;m<8;m++){ V r(N,1.); double z=0;
    for(int x=0;x<8;x++) for(int p=0;p<3;p++){ int j=pl[p][0],k=pl[p][1],q=E(x,j)^E(x^(1<<j),k)^E(x^(1<<k),j)^E(x,k); double s=(m>>p&1)&&!(x>>j&1)&&!(x>>k&1)?-u:u; for(size_t i=0;i<N;i++) r[i]*=par(i,q)?1-s:1+s; }
    double M2=0; for(double x:r) M2+=x*x/N; H(r); for(double&x:r) x/=N; z=r[0];
    // exacto: W(e) = sum_{s,s'} e_s e_s' M(s+s')^2 por convolucion en la clase neutra
    V p(N); for(size_t s=0;s<N;s++) p[s]=r[s]*r[s]; H(p); double W[8],Y[8];
    for(int e=0;e<8;e++){ V f(N,0.); for(int s:C[e]) f[s]=pow(u,__builtin_popcount(s)); H(f); long double a=0; for(size_t s=0;s<N;s++) a+=(long double)p[s]*f[s]*f[s]; W[e]=a/N; }
    double c6=0; for(int s:C[0]) if(__builtin_popcount(s)>=4) c6+=pow(u,2*__builtin_popcount(s));
    double S4=0; for(int s:C[0]) if(__builtin_popcount(s)==4) S4+=r[s]*r[s];
    Y[0]=z*z+2*pow(u,4)*S4+2*pow(u,6)*(M2-z*z-S4)+M2*c6;
    for(int e=1;e<8;e++){ double t=0; int g=e==1?0:e==2?1:e==4?2:-1; Y[e]=0; for(int s:C[e]) if(g<0||__builtin_popcount(s)>2) t+=pow(u,2*__builtin_popcount(s)); Y[e]=M2*t;
      if(g>=0){ double d=0; for(int a:rec[g]) for(int b:rec[g]) d+=r[a^b]*r[a^b]; Y[e]+=pow(u,4)*d+8*pow(u,6)*M2; } }
    for(int e=0;e<8;e++) if(W[e]>Y[e]*(1+1e-9)){ bien=false; printf("VIOLADA u=%g m=%d e=%d W=%.9g Y=%.9g\n",u,m,e,W[e],Y[e]); }
    if(m==0||m==7) printf("u=%.4f m=%d  neutro %.7f <= %.7f   un flujo %.4g <= %.4g   dos %.3g <= %.3g   tres %.3g <= %.3g\n",u,m,W[0],Y[0],W[1],Y[1],W[3],Y[3],W[7],Y[7]); }
  puts(bien?"BIEN: conteos y cotas":"HAY FALLAS"); return !bien; }
