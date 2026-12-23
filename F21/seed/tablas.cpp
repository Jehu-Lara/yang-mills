// Tabla exacta (enteros) de etiquetas admisibles en el toro 2^d con cargas J: E, flujo e, prod(n+1), prod Inv_x -> cuantas.
#include <bits/stdc++.h>
using namespace std; int d,Emax,V,L; int en[24][2],cr[24]; int last_[8]; vector<int> inc[8]; int J[8]; int n[24];
map<array<long long,4>,long long> out;
long long inv(vector<int> a){ vector<long long> v(1,1); for(int x:a){ vector<long long> w(v.size()+x,0);
  for(size_t k=0;k<v.size();k++) if(v[k]) for(int j=abs((int)k-x);j<=(int)k+x;j+=2) w[j]+=v[k]; v=w;} return v[0];}
void rec(int i,int E){
  if(i==L){ int e=0; long long p=1,I=1; for(int l=0;l<L;l++){ if(n[l]&1) e^=cr[l]; p*=n[l]+1;}
    for(int x=0;x<V;x++){ vector<int>a; if(J[x])a.push_back(J[x]); for(int l:inc[x]) if(n[l])a.push_back(n[l]); I*=inv(a);}
    if(I) out[{E,e,p,I}]++; return;}
  for(int v=0;E+v<=Emax;v++){ n[i]=v; bool ok=true;
    for(int k=0;k<2;k++){int x=en[i][k]; if(last_[x]==i){int s=J[x],m=J[x]; for(int l:inc[x]){s+=n[l];m=max(m,n[l]);} if(s%2||2*m>s) ok=false;}}
    if(ok) rec(i+1,E+v);} n[i]=0;}
int main(int c,char**v){ d=atoi(v[1]);Emax=atoi(v[2]); V=1<<d; for(int k=3;k<c;k++)J[k-3]=atoi(v[k]);
  for(int x=0;x<V;x++) for(int j=0;j<d;j++){ en[L][0]=x;en[L][1]=x^(1<<j); cr[L]=(x>>j&1)?(1<<j):0; L++;}
  for(int l=0;l<L;l++) for(int k=0;k<2;k++){inc[en[l][k]].push_back(l); last_[en[l][k]]=l;}
  rec(0,0); printf("# d=%d Emax=%d J=",d,Emax); for(int x=0;x<V;x++)printf("%d ",J[x]); puts("");
  for(auto&o:out) printf("%lld %lld %lld %lld %lld\n",o.first[0],o.first[1],o.first[2],o.first[3],o.second);}
