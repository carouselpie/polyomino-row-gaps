// Moments of all connected segments of one shape at complex points x (automaton of Prop. A).
// usage: segval "b1 b2 ..." re im [re im ...]   prints the 4 moments per point
#include <cstdio>
#include <cstdlib>
#include <vector>
#include <map>
#include <unordered_map>
#include <string>
#include <sstream>
#include <algorithm>
#include <cstdint>
typedef long double R; struct C{R a,b;};
static inline C operator+(C x,C y){return{x.a+y.a,x.b+y.b};}
static inline C operator-(C x,C y){return{x.a-y.a,x.b-y.b};}
static inline C operator*(C x,C y){return{x.a*y.a-x.b*y.b,x.a*y.b+x.b*y.a};}
static inline C inv(C x){R n=x.a*x.a+x.b*x.b;return{x.a/n,-x.b/n};}
int main(int c,char**v){
  std::vector<int> b;{std::istringstream s(v[1]);int t;while(s>>t)b.push_back(t);}
  int n=b.size(),np=(c-2)/2;std::vector<std::vector<C>> pw(np,std::vector<C>(n+1));
  for(int i=0;i<np;i++){pw[i][0]={1,0};C x={(R)strtold(v[2+2*i],0),(R)strtold(v[3+2*i],0)};for(int m=1;m<=n;m++)pw[i][m]=pw[i][m-1]*x;}
  // state: 4 bits phase + 3 bits label (0 = closed) per row, processed by increasing (sum of phases, -blocks)
  typedef uint64_t K;int maxp=0;for(int t:b)maxp+=2*t;
  std::vector<std::vector<std::unordered_map<K,std::vector<C>>>> L(maxp+1,std::vector<std::unordered_map<K,std::vector<C>>>(n+2));
  L[0][0][0]=std::vector<C>(4*np,C{0,0});for(int i=0;i<np;i++)L[0][0][0][4*i]={1,0};
  std::vector<C> out(4*np,C{0,0});size_t states=0;
  for(int s=0;s<=maxp;s++)for(int bl=n;bl>=0;bl--){auto&M=L[s][bl];for(auto&kv:M){states++;
    K k=kv.first;int p[16],l[16];int O=0,oc=0;for(int r=0;r<n;r++){p[r]=(k>>(7*r))&15;l[r]=(k>>(7*r+4))&7;if(l[r]){O|=1<<r;oc++;}}
    auto V=kv.second;int i0=O&1,j0=(O>>(n-1))&1;
    if(O)for(int i=0;i<np;i++){C y=pw[i][oc],d=inv(C{1,0}-y),yd=y*d;C a=V[4*i]*d,B=V[4*i+1]*d,G=V[4*i+2]*d,E=V[4*i+3]*d;
      C a1=a*yd;C z={0,0};
      if(i0)B=B+a1; if(j0)G=G+a1;
      C e=E; if(j0)e=e+V[4*i+1]*d*yd; if(i0)e=e+V[4*i+2]*d*yd; if(i0&&j0){e=e+a1+(a1*yd)*C{2,0};}
      V[4*i]=a;V[4*i+1]=B;V[4*i+2]=G;V[4*i+3]=e;}
    bool acc=bl==1;for(int r=0;r<n&&acc;r++)if(p[r]<2*b[r]-1)acc=false;
    if(acc)for(int t=0;t<4*np;t++)out[t]=out[t]+V[t];
    for(int m=1;m<(1<<n);m++){if(m==O&&O){ // may merge blocks
        }
      int q[16],nl[16];bool ok=true;int ns=0;for(int r=0;r<n;r++){bool in=(m>>r)&1,op=p[r]&1;q[r]=(in==op)?p[r]:p[r]+1;if(q[r]>2*b[r]){ok=false;break;}ns+=q[r];}
      if(!ok)continue;
      int seen=0,all=0;for(int r=0;r<n;r++)if(l[r]){all|=1<<l[r];if((m>>r)&1)seen|=1<<l[r];}
      if(seen!=all)continue;
      for(int r=0;r<n;r++)nl[r]=((m>>r)&1)?(l[r]?l[r]:20+r):0;
      for(int r=0;r+1<n;r++)if(nl[r]&&nl[r+1]&&nl[r]!=nl[r+1]){int o=nl[r+1],w=nl[r];for(int t=0;t<n;t++)if(nl[t]==o)nl[t]=w;}
      int mp[40]={0},cnt=0;K nk=0;for(int r=0;r<n;r++){int w=0;if(nl[r]){if(!mp[nl[r]])mp[nl[r]]=++cnt;w=mp[nl[r]];}nk|=(K)(q[r]|(w<<4))<<(7*r);}
      if(nk==k)continue;
      auto&T=L[ns][cnt][nk];if(T.empty())T.assign(4*np,C{0,0});
      int pc=__builtin_popcount(m),i1=m&1,j1=(m>>(n-1))&1;
      for(int i=0;i<np;i++){C w=pw[i][pc];C a=V[4*i]*w,B=V[4*i+1]*w,G=V[4*i+2]*w,E=V[4*i+3]*w;
        T[4*i]=T[4*i]+a;T[4*i+1]=T[4*i+1]+B;T[4*i+2]=T[4*i+2]+G;T[4*i+3]=T[4*i+3]+E;
        if(i1)T[4*i+1]=T[4*i+1]+a;if(j1)T[4*i+2]=T[4*i+2]+a;
        if(j1)T[4*i+3]=T[4*i+3]+B;if(i1)T[4*i+3]=T[4*i+3]+G;if(i1&&j1)T[4*i+3]=T[4*i+3]+a;}
    }}
    std::unordered_map<K,std::vector<C>>().swap(M);}
  printf("%lu\n",(unsigned long)states);for(auto&z:out)printf("%.21Lg %.21Lg\n",z.a,z.b);
}
