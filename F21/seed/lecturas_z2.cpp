// Las hipotesis de lectura con torsion (`Caja` en Torsiones.lean) en un modelo real y exacto: gauge Z2 en el toro 2^4.
// F(t;m) = Tr(C_t T_m^2) con los 2^24 estados de la rebanada 2^3. Leer en otra direccion debe dar la misma Z:
//   F(t12,t13,t14; t23,t24,t34) = F(t12,t23,t24; t13,t14,t34) = F(t13,t23,t34; t12,t14,t24) = F(t14,t24,t34; t12,t13,t23).
// Control que debe fallar: la primera igualdad con dos torsiones cambiadas de sitio. Uso: lecturas_z2 [t]
#include <bits/stdc++.h>
using namespace std; const int n=24; const size_t N=1u<<n; typedef vector<double> V;
void H(V&a){ for(int i=0;i<n;i+=1){ size_t h=size_t(1)<<i; for(size_t b=0;b<N;b+=2*h) for(size_t k=b;k<b+h;k++){double x=a[k],y=a[k+h];a[k]=x+y;a[k+h]=x-y;} } }
int E(int x,int j){return 1<<(3*x+j);} int par(size_t s,int m){return __builtin_popcountll(s&m)&1;}
int main(int c,char**v){ double t=c>1?atof(v[1]):.4; int pl[3][2]={{0,1},{0,2},{1,2}}; double F[8][8];
  V e(N),E0; for(size_t s=0;s<N;s++){ double r=pow(t,__builtin_popcountll(s)); for(int x=0;x<8&&r;x++){int m=0; for(int j=0;j<3;j++) m^=E(x,j)^E(x^(1<<j),j); if(par(s,m)) r=0;} e[s]=r;}
  E0=e; H(E0); vector<vector<float>> Et(8,vector<float>(N)); int cr[3]={0,0,0}; for(int x=0;x<8;x++)for(int j=0;j<3;j++) if(x>>j&1) cr[j]|=E(x,j);
  for(int q=0;q<8;q++){ V f=e; for(int j=0;j<3;j++) if(q>>j&1) for(size_t s=0;s<N;s++) if(par(s,cr[j])) f[s]=-f[s]; H(f); for(size_t s=0;s<N;s++) Et[q][s]=float(f[s]*E0[s]/N);}
  for(int m=0;m<8;m++){ V r(N,1.); for(int x=0;x<8;x++) for(int p=0;p<3;p++){ int j=pl[p][0],k=pl[p][1]; int q=E(x,j)^E(x^(1<<j),k)^E(x^(1<<k),j)^E(x,k);
      double s=(m>>p&1)&&!(x>>j&1)&&!(x>>k&1)?-t:t; for(size_t i=0;i<N;i++) r[i]*=par(i,q)?1-s:1+s; }
    H(r); for(double&x:r) x=(x/N)*(x/N); H(r); for(int q=0;q<8;q++){ long double a=0; for(size_t s=0;s<N;s++) a+=(long double)r[s]*Et[q][s]; F[q][m]=a; } }
  auto G=[&](int a,int b,int c,int d,int f,int g){return F[a|b<<1|c<<2][d|f<<1|g<<2];}; double z=F[0][0],d2=0,d3=0,d4=0,mal=0,W=1e9,lo=1e9,hi=0;
  for(int i=0;i<64;i++){ int a=i&1,b=i>>1&1,c=i>>2&1,d=i>>3&1,f=i>>4&1,g=i>>5&1; double x=G(a,b,c,d,f,g); lo=min(lo,x/z);hi=max(hi,x/z);
    d2=max(d2,fabs(x-G(a,d,f,b,c,g))/z); d3=max(d3,fabs(x-G(b,d,g,a,c,f))/z); d4=max(d4,fabs(x-G(c,f,g,a,b,d))/z); mal=max(mal,fabs(x-G(a,c,f,b,d,g))/z); }
  for(int m=0;m<8;m++) for(int q=0;q<8;q++){ double w=0; for(int k=0;k<8;k++) w+=(__builtin_popcount(q&k)&1?-1:1)*F[k][m]/8; W=min(W,w/z);}
  printf("t=%g Z=%.10f\nZ[tau]/Z entre %.6f y %.6f\nlectura 1 frente a 2, 3 y 4: %.1e %.1e %.1e\ncontrol con torsiones cambiadas: %.1e (debe ser grande)\nW minima: %.2e (no negativa)\n",t,z,lo,hi,d2,d3,d4,mal,W);
  return max({d2,d3,d4})<1e-6&&mal>1e-3&&W>-1e-6?0:1; }
