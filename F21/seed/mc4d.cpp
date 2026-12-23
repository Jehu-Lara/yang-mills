// Monte Carlo independiente: SU(2) Wilson en toro de lados dados con torsion por plano.
// mide d/db log Znorm[tau] = sum_p (<tr U_p/2> - I2/I1) ; y observables 3D opcionales
// uso: mc D n1..nD mascara_planos(bits en orden 01,02,03,12,13,23) beta barridos semilla
#include <bits/stdc++.h>
#include <thread>
using namespace std; typedef array<double,4> Q;
static inline Q mul(const Q&a,const Q&b){return{a[0]*b[0]-a[1]*b[1]-a[2]*b[2]-a[3]*b[3],a[0]*b[1]+a[1]*b[0]+a[2]*b[3]-a[3]*b[2],a[0]*b[2]-a[1]*b[3]+a[2]*b[0]+a[3]*b[1],a[0]*b[3]+a[1]*b[2]-a[2]*b[1]+a[3]*b[0]};}
static inline Q dag(const Q&a){return{a[0],-a[1],-a[2],-a[3]};}
struct R{uint64_t s[4];R(uint64_t x){for(auto&z:s){x+=0x9e3779b97f4a7c15ULL;uint64_t y=x;y=(y^(y>>30))*0xbf58476d1ce4e5b9ULL;y=(y^(y>>27))*0x94d049bb133111ebULL;z=y^(y>>31);}}
 static uint64_t rl(uint64_t x,int k){return(x<<k)|(x>>(64-k));} double u(){uint64_t r=rl(s[1]*5,7)*9,t=s[1]<<17;s[2]^=s[0];s[3]^=s[1];s[1]^=s[2];s[0]^=s[3];s[2]^=t;s[3]=rl(s[3],45);return((r>>11)+0.5)/9007199254740992.0;}};
double I(int n,double x){double t=pow(x/2,n)/tgamma(n+1.),s=0;for(int k=0;k<60;k++){s+=t;t*=(x/2)*(x/2)/((k+1.)*(k+1.+n));}return s;}
static inline double rat(double x){double y=x*x/4,s=0,q=0,a=1,b=.5;for(int k=0;k<14;k++){s+=a;q+=b;a*=y/((k+1.)*(k+2.));b*=y/((k+1.)*(k+3.));}return x/2*q/s;}
int main(int c,char**v){int D=atoi(v[1]);vector<int>n(D);for(int i=0;i<D;i++)n[i]=atoi(v[2+i]);int mask=atoi(v[2+D]);double b=atof(v[3+D]);long ns=atol(v[4+D]);int seed=atoi(v[5+D]);
 int V=1;for(int x:n)V*=x; vector<vector<int>>up(D,vector<int>(V)),dn(D,vector<int>(V)),co(D,vector<int>(V));
 for(int x=0;x<V;x++){int y=x,st=1;for(int i=0;i<D;i++){int k=y%n[i];y/=n[i];co[i][x]=k;up[i][x]=x+((k+1)%n[i]-k)*st;dn[i][x]=x+((k+n[i]-1)%n[i]-k)*st;st*=n[i];}}
 auto pl=[&](int i,int j){if(i>j)swap(i,j);int q=0;for(int a=0;a<D;a++)for(int e=a+1;e<D;e++){if(a==i&&e==j)return q;q++;}return -1;};
 auto sg=[&](int x,int i,int j){return((mask>>pl(i,j))&1)&&co[i][x]==0&&co[j][x]==0?-1.:1.;};
 vector<Q>U(V*D,Q{1,0,0,0});R r(seed);for(auto&q:U){double s=0;for(double&z:q){z=r.u()-.5;s+=z*z;}for(double&z:q)z/=sqrt(s);}int NP=V*D*(D-1)/2;double u1=I(2,b)/I(1,b);
 auto staple=[&](int x,int i){Q s{0,0,0,0};for(int j=0;j<D;j++)if(j!=i){int xi=up[i][x],xj=up[j][x],xd=dn[j][x],xid=dn[j][xi];
   Q a=mul(mul(U[xi*D+j],dag(U[xj*D+i])),dag(U[x*D+j]));double g=sg(x,i,j);Q e=mul(mul(dag(U[xid*D+j]),dag(U[xd*D+i])),U[xd*D+j]);double h=sg(xd,i,j);for(int k=0;k<4;k++)s[k]+=g*a[k]+h*e[k];}return s;};
 const int NO=8;vector<double>B;double acc=0;vector<double>o(NO,0),bl(NO,0);vector<vector<double>>BB(NO);long nb=max(1L,ns/64),cn=0;
 for(long t=-1000;t<ns;t++){double der=0;
  for(int x=0;x<V;x++)for(int i=0;i<D;i++){Q s=staple(x,i);double k=sqrt(s[0]*s[0]+s[1]*s[1]+s[2]*s[2]+s[3]*s[3]),a=b*k; 
    if(t>=0) der+=k*rat(a)*0.25; double a0; double em=exp(-2*a);
    do{a0=1+log(em+(1-em)*r.u())/a;double z=r.u();if(z*z<1-a0*a0)break;}while(1);
    double rr=sqrt(max(0.,1-a0*a0)),ct=2*r.u()-1,st=sqrt(1-ct*ct),ph=6.283185307179586*r.u();Q w{a0,rr*st*cos(ph),rr*st*sin(ph),rr*ct};Q sh{s[0]/k,s[1]/k,s[2]/k,s[3]/k};U[x*D+i]=mul(w,dag(sh));}
  if(t<0)continue; o[0]=der-NP*u1;
  if(D==3&&V==8){ // observables del toro 2^3
    auto line=[&](int x,int i){return 2*mul(U[x*D+i],U[up[i][x]*D+i])[0];};
    double p1=0,p2=0,ad=0,di=0,l2=0,l4=0,l22=0;int np=0;
    for(int x=0;x<V;x++)for(int i=0;i<D;i++)for(int j=i+1;j<D;j++){double h=sg(x,i,j)*2*mul(mul(U[x*D+i],U[up[i][x]*D+j]),mul(dag(U[up[j][x]*D+i]),dag(U[x*D+j])))[0];p1+=h;p2+=h*h-1;np++;}
    int m=0,m2=0,m3=0;for(int i=0;i<3;i++){int j=(i+1)%3,k=(i+2)%3;for(int a=0;a<2;a++)for(int e=0;e<2;e++){int x=0;if(a)x=up[j][x];if(e)x=up[k][x];double L=line(x,i),A1=line(up[j][x],i),A2=line(up[k][x],i),D1=line(up[j][up[k][x]],i);
      ad+=L*A1+L*A2;di+=L*D1;l2+=L*L-1;l4+=L*L*L*L-3*L*L+1;l22+=(L*L-1)*(A1*A1-1);m+=2;m2++;m3++;}}
    o[1]=p1/np;o[2]=p2/np;o[3]=ad/m;o[4]=di/m2;o[5]=l2/m2;o[6]=l4/m2;o[7]=l22/m3;}
  for(int k=0;k<NO;k++)bl[k]+=o[k]; if(++cn==nb){for(int k=0;k<NO;k++){BB[k].push_back(bl[k]/nb);bl[k]=0;}cn=0;}}
 printf("%g %d",b,mask);for(int k=0;k<(D==3&&V==8?NO:1);k++){double m=0,s=0;int N=BB[k].size();for(double x:BB[k])m+=x;m/=N;for(double x:BB[k])s+=(x-m)*(x-m);printf(" %.6g(%.2g)",m,sqrt(s/N/(N-1)));}puts("");}
