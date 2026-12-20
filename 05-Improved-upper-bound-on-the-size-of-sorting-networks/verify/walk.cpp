// Verify the variable-depth, history-dependent compression certificate.
// Compile as C++17 with __int128. No floating point in any proof decision.
#include "dyadic.hpp"
#include <iostream>
#include <fstream>
#include <vector>
#include <ctime>
#include <string>
#include <iomanip>
#ifdef _OPENMP
#include <omp.h>
#endif
using std::max;
using std::min;
using std::vector;
using Vec=vector<Int>;

struct Certificate{
    int N,M,G,D,R,A;
    Int alpha,rho,m[3]={Q,Q,Q};
    Vec q,b,g,U,k;
    explicit Certificate(const char* path){
        std::ifstream f(path);
        require(bool(f));
        f>>N>>M>>G>>alpha>>rho>>R>>m[0]>>m[1];
        require(f && 2<=N&&N<2048&&2<=M&&M<=120&&2<=G&&G<=64);
        require(Q/2<alpha&&alpha<Q&&rho>Q/2&&rho<Q);
        require(2<=R&&R<=8&&M*(2*R-1)<=512);
        require(rho<m[0]&&m[0]<=m[1]&&m[1]<=Q);
        // This driver certifies one specific set of theorem parameters.
        require(N==240 && M==40 && G==12 && R==4);
        require(alpha==3518437208883 && rho==4096270151698);
        require(m[0]==4323911652122 && m[1]==4360821545986);
        A=M*G;D=A*(2*R-1);
        auto grid=[&](Vec &v,int n,Int start,Int limit){
            v.resize(n);
            for(auto &a:v){f>>a;require(f&&a>=start&&a<=limit);}
            require(v[0]==start);
            for(int j=1;j<n;j++)require(v[j-1]<v[j]);
        };
        grid(q,N,Q,64*Q);require(q.back()==64*Q);
        grid(b,M,0,32*Q);grid(g,G,0,2*Q);grid(k,R,0,2*Q);
        U.resize(5*N*D);
        for(auto &a:U){f>>a;require(f&&0<a&&a<8*Q);}
        f>>std::ws;require(f.eof());
    }
};
struct Axis{
    int j;
    Int lo,hi;
    Axis()=default;
    Axis(const Vec&g, Int x){
        const int n=g.size();require(x>=g.front());
        if(x>=g.back()){j=n-2;lo=hi=Q;return;}
        j=std::upper_bound(g.begin(),g.end(),x)-g.begin()-1;
        lo=quotient(x-g[j],g[j+1]-g[j]);hi=lo+1;
    }
    Int at(const Int *v,int d,bool upper)const{
        Int a=v[j*d],r=v[(j+1)*d]-a;
        return upper?a+up(r,r>0?hi:lo):a+down(r,r>0?lo:hi);
    }
};
struct Segment{
    Axis a,b;
    Segment()=default;
    Segment(const Vec &q,Int l,Int r):a(q,l),b(q,r){require(l<=r);}
    Int high(const Int*v,int d)const{
        Int y=max(a.at(v,d,true),b.at(v,d,true));
        for(int j=a.j+1;j<=b.j;j++)y=max(y,v[j*d]);
        return y;
    }
    Int low(const Int*v,int d)const{
        Int y=min(a.at(v,d,false),b.at(v,d,false));
        for(int j=a.j+1;j<=b.j;j++)y=min(y,v[j*d]);
        return y;
    }
};
// q=-log2(p), z=1/q, Z=ln(2)+z*hbar(p), xi=z/Z=p/H(p).
struct Strip{
    Int q0,q1,z0,z1,p0,p1,Hlo,Hhi,xi0,xi1,Zhi;
    Segment span;
    Strip(const Certificate&c,bool tail,Int a,Int b){
        require(a<=b);
        if(tail){
            require(0<=a&&b<=ceilquot(Q,65*Q));
            q0=q1=65*Q;z0=a;z1=b;p0=0;p1=1;
        }else{
            require(Q<=a&&b<=65*Q);
            q0=a;q1=b;z0=quotient(Q,b);z1=ceilquot(Q,a);
            p0=max<Int>(0,power2(-b,false));p1=min(HALF,power2(-a,true));
        }
        Hlo=hbar(p1,false);Hhi=hbar(p0,true);
        xi0=quotient(z0,L.hi+up(z0,Hhi));xi1=ceilquot(z1,L.lo+down(z1,Hlo));
        Zhi=L.hi+up(z1,Hhi);
        span=Segment(c.q,q0,q1);
    }
};
inline Int entropyLo(Int x){
    return x?down(x,logN(x).lo):0;
}
inline Int divLo(Int x,Int y){ // x log(x/y)-x+y
    require(y>0);
    return max<Int>(0,entropyLo(x)-up(x,logN(y).hi)-x+y);
}
Int costLo(const Strip&s,Int t0,Int t1){
    // I/H is a sum of three nonnegative terms. At fixed p it is
    // minimized at t=1-p, so first move t toward that point.
    bool pos=t1+s.p1<Q;
    if(!pos&&t0+s.p0<=Q)return 0;
    Int t=pos?t1:t0, r=Q-t, p=pos?s.p1:s.p0;
    // First term. The second lower bound avoids losing log(1/p)
    // when the p interval touches zero.
    Int c=entropyLo(r)-r+s.p0;
    Int first=down(s.xi0,divLo(r,p));
    Int a=down(r,L.lo)+down(c,c>0?s.z0:s.z1);
    if(a>0)first=max(first,quotient(a,s.Zhi));
    Int second=2*down(s.xi0,divLo(t,Q-p));
    // Third term. phi(y)=(1+y) ln(1+y)-y. On either ray
    // phi(y)/|y| increases with |y| by convexity.
    Int delta=std::abs(r-p);
    Int y=quotient(down(s.p0,delta),up(Q-s.p0,Q-s.p0));
    require(0<=y&&y<=Q);
    Int third=0;
    if(y>0){
        Int v=pos?y:-y;
        Int ratio=max<Int>(0,quotient(entropyLo(Q+v)-v,y));
        third=down(s.xi0,down(delta,ratio));
    }
    return (first+second+third)/2;
}
struct Kid{
    Int w,F,Fl,z,prev,mass,frac0,frac1;
    Segment span;
    void init(const Certificate &c,const Strip&s,Int t0,Int t1,bool right,bool reflect){
        Int vl,vh,R,ell;
        if(!right){
            vl=Q-t1;vh=Q-t0;
            R=vh+ceilquot(up(s.p1,up(vh,Q-vh)),Q-s.p1);
            z=quotient(down(t0,s.p0),Q-s.p0);
        }else{
            vl=Q+t0;vh=Q+t1;
            if(s.p1>Q/4)vl=min(vl,quotient(Q,s.p1)-Q-t1);
            if(s.p0>Q/4)vh=min(vh,ceilquot(Q,s.p0)-Q-t0);
            // v(1-pv)/(1-p) is decreasing in p at v>=1. Maximize
            // in the raw, unfolded v interval at p=p0.
            Int r;
            if(down(s.p0,Q+t0)>=HALF)r=Q+t0;
            else if(up(s.p0,Q+t1)<=HALF)r=Q+t1;
            else r=0;
            if(r)R=r-quotient(down(s.p0,down(r,r-Q)),Q-s.p0);
            else R=ceilquot(Q/4,down(s.p0,Q-s.p0));
            z=t0;
        }
        require(0<=vl&&vl<=vh&&vh<=2*Q);
        R=min(2*Q,R);
        w=(power(R,c.alpha,true)+1)/2;
        Int xl=vh?max(Q,s.q0-logB(vh,true)):64*Q;
        Int xh=vl?max(Q,s.q1-logB(vl,false)):64*Q;
        span=Segment(c.q,min(64*Q,xl),min(64*Q,xh));
        require(0<=z&&z<=Q);
        ell=logB(Q+z+down(z,Q-z)/8,false);
        if(!vl){F=Fl=prev=mass=frac0=frac1=0;return;}
        // F=(H_i/X_i^alpha)/(H/X^alpha).
        // Bound the ratio of complements, then minimize
        // v^(1-alpha) * (1+xi*(D-ln v)) at endpoints of v.
        Int p=vl<Q?s.p1:s.p0;
        Int base=quotient(Q-p,Q-down(p,vl));
        Int con=hbar(min(HALF,up(s.p1,vh)),false)-s.Hhi;
        auto scale=[&](Int v){
            Int z=con-logN(v).hi;
            Int t=Q+down(z,z<0?s.xi1:s.xi0);
            return down(power(v,Q-c.alpha,false),max<Int>(0,t));
        };
        F=down(power(base,c.alpha,false),min(scale(vl),scale(vh)));
        Fl=down(F,max<Int>(0,ell));
        prev=down(down(F,c.rho),quotient(quotient(z,Q+z),L.hi));
        // Smaller child rate z, larger child rate 4z/(1+z)^2.
        Int s0=down(Q+z,Q+z),s1=up(Q+z,Q+z);
        mass=down(F,(z+quotient(4*z,s1))/5);
        Int low=quotient(4*(s0-Q),3*(s0+4*Q));
        Int high=ceilquot(4*(s1-Q),3*(s1+4*Q));
        frac0=right&&!reflect?Q-high:low;
        frac1=right&&!reflect?Q-low:high;
        require(0<=frac0&&frac0<=frac1&&frac1<=Q);
    }
};
// A separate interval proof is required for each possible fold direction.
struct Cache {
    const Certificate&c;
    Vec stamp,val;
    Int tag=0;
    Kid kid;
    int offset=0;
    explicit Cache(const Certificate&q):c(q),stamp(c.A*c.R,-1),val(c.A*c.R){}
    void init(const Strip&s,Int t0,Int t1,bool right,bool reflect,int state){
        kid.init(c,s,t0,t1,right,reflect);++tag;
        require(0<=state && state<=4);
        int v=right?min(4,state+1):max(0,state-1);
        if(reflect)v=4-v;
        offset=v*c.D*c.N;
        int u=right?4-state:state;
        Int m=c.m[min(u,4-u)];
        Int factor=u<=2?m:ceilquot(Q,m);
        Int inverse=u<=2?quotient(Q,m):m;
        kid.w=up(kid.w,factor);
        for(Int*value:{&kid.F,&kid.Fl,&kid.mass,&kid.prev})*value=down(*value,inverse);
    }
    static Int mix(Int a,Int b,Int f){return a+up(f,b-a);}
    Int at(int j){
        require(0<=j && j<c.A*c.R);
        if(stamp[j]!=tag){
            Int v=kid.span.high(c.U.data()+offset+j,c.D);
            if(j>=c.A){
                Int w=kid.span.high(c.U.data()+offset+j+c.A*(c.R-1),c.D);
                v=mix(v,w,w>v?kid.frac1:kid.frac0);
            }
            val[j]=up(kid.w,v);
            stamp[j]=tag;
        }
        return val[j];
    }
    Int boundedPrice(Int v,Int xi){
        // A child can pay the g,k terms out of an explicit upper bound
        // on its minority. This optional check is only used on the tail.
        Axis y(c.b,down(kid.F,v));
        Int best=16*Q;
        for(int h=0;h<2*c.R-1;h++){
            Int K=c.k[h<c.R?h:h-c.R+1];
            for(int j=0;j<c.G;j++){
                int i=h*c.A+y.j*c.G+j;
                Int a=kid.span.high(c.U.data()+offset+i,c.D);
                Int b=kid.span.high(c.U.data()+offset+i+c.G,c.D);
                Int fee=up(xi,up(c.g[j],L.hi)+(5*K+1)/2);
                best=min(best,mix(a,b,y.lo)+fee);
            }
        }
        require(best<16*Q);
        return up(kid.w,best);
    }
    Int price(Int v,Int u,Int bonus){
        Axis y(c.b,down(kid.F,v)),z(c.g,down(kid.Fl,u)+bonus),t(c.k,down(kid.mass,u));
        int j=y.j*c.G+z.j+t.j*c.A;
        auto plane=[&](int i){
            if(z.lo==0)return mix(at(i),at(i+c.G),y.lo);
            return mix(mix(at(i),at(i+1),z.lo),mix(at(i+c.G),at(i+c.G+1),z.lo),y.lo);
        };
        Int w=plane(j);
        if(t.lo==0)return w;
        return mix(w,plane(j+c.A),t.lo);
    }
};
struct Pending{int row;Int guess;};
struct Work{
    const Certificate &c;
    Cache l,r;
    int state=0;bool fold=false;
    Int calls=0,planes=0,trials=0;
    explicit Work(const Certificate&x):c(x),l(x),r(x){}
    bool check(Int base,Int p,Int kl,Int kr,Int B,bool last,Int&err,Int&hint,int depth){
        Int a=down(kl,l.kid.prev),b=down(kr,r.kid.prev);
        auto score=[&](Int u){
            require(0<=u&&u<=9*Q);
            ++trials;
            return l.price(p+u,u,a)+r.price(p+u,u,b)+up(B,u)-base;
        };
        Int u=hint,best=score(u);
        if(best<=0)return true;
        if(last){
            // Last resort. This grid is only a witness search.
            for(Int r=1;r<=9*4096;r++)if(score(r*(Q/4096))<=0)return true;
        }else if(depth>=18&&(p<Q/2||depth>=28)){
            if(score(Q/2)<=0||score(5*(Q/8))<=0||score(3*(Q/4))<=0)return true;
            if(depth>=25){
                Int step=(depth<31?Q/16:(depth<37?Q/128:Q/1024));
                Int cap=(depth<36?2*Q:9*Q);
                for(Int r=step;r<=cap;r+=step)if(score(r)<=0)return true;
            }
        }
        // The guesses are not trusted. Only an actual inequality can succeed.
        bool broad=last||!u||depth%6==1;
        if(broad){
            if(u){u=0;best=score(u);if(best<=0)return true;}
            // A coarse scan helps when the interpolated surface is nonconvex.
            if(!last&&depth<7&&score(Q/2048)>=best){err=best;return false;}
            for(Int h=Q/4;h>=Q/64;h/=2){
                Int v=score(h);if(v<=0)return true;
                if(v<best){u=h;best=v;break;}
            }
            if(!last&&!u&&score(Q/2048)>=best){err=best;return false;}
        }
        Int finish=last?1:(Q>>(5+depth/3));
        Int start=broad?Q/4:4*finish;
        for(Int h=start;h>=finish;h/=2){
            Int v=u+h<=9*Q?score(u+h):16*Q;
            if(v<best){
                do{
                    if(v<=0)return true;
                    u+=h;best=v;
                    if(u+h>9*Q)break;
                    v=score(u+h);
                }while(v<best);
            }else if(u>=h){
                v=score(u-h);
                if(v<best){
                    do{
                        if(v<=0)return true;
                        best=v;u-=h;
                        if(u<h)break;
                        v=score(u-h);
                    }while(v<best);
                }
            }
        }
        hint=u;err=best;
        return false;
    }
    bool rectangle(bool tail,Int a,Int b,Int lo,Int hi,const Pending*source,int count,int depth){
        require(a<b && 0<=lo && lo<hi && hi<=Q && count>0 && count<=512);
        ++calls;
        Strip s(c,tail,a,b);
        if(fold?up(s.p1,Q+hi)<HALF:down(s.p0,Q+lo)>HALF)return true;
        Int I=costLo(s,lo,hi),A=down(down(lo,L.lo),s.xi0);
        l.init(s,lo,hi,false,false,state);r.init(s,lo,hi,true,fold,state);
        Int extra=up(up(hi,s.xi1),2*Q-l.kid.z-r.kid.z);
        Int B=max<Int>(0,Q-I-A)+(extra+127)/128;
        Pending rest[512];int len=0;
        bool last=depth>=64||(b-a<=4&&hi-lo<=4);
        for(int i=0;i<count;i++){
            ++planes;
            int row=source[i].row;
            int h=row/c.M,k=row%c.M;
            Int K=c.k[h<c.R?h:h-c.R+1];
            Int kl=h<c.R?K:4*K,kr=h<c.R?4*K:K;
            Int rhs=16*Q;
            for(int j=0;j<c.G;j++){
                Int t=s.span.low(c.U.data()+state*c.N*c.D+row*c.G+j,c.D);
                rhs=min(rhs,t+down(c.g[j],A));
            }
            Int p=down(c.rho,c.b[k]);
            Int base=down(c.rho,rhs)+down(p,I);
            Int err=0,hint=source[i].guess;
            if(!check(base,p,kl,kr,B,last,err,hint,depth)){
                if(tail&&s.z1<Q/300&&depth>=10){
                    Int xi=ceilquot(s.z1,down(L.lo,Q-s.z1));
                    if(l.boundedPrice(p,xi)+r.boundedPrice(p,xi)<=base)continue;
                }
                if(last){
                    std::cerr<<"FAILED h="<<state<<" fold="<<fold<<" tail="<<tail<<" a="<<a<<" b="<<b<<" t0="<<lo<<" t1="<<hi<<" row="<<row
                             <<"  approx q,t,b,K,lhs-rhs "<<double(a)/Q<<" "<<double(lo)/Q<<" "<<double(c.b[k])/Q<<" "<<double(K)/Q<<" "<<double(err)/Q<<std::endl;
                    return false;
                }
                rest[len++]={row,hint};
            }
        }
        if(!len)return true;
        // This heuristic only chooses the direction of bisection.
        Int scale=Int(1)<<((63-__builtin_clzll(Q-lo))/2);
        Int dx=tail?(b-a)*128:quotient(b-a,up(min(12*Q,s.q1),min(12*Q,s.q1)));
        Int dt=Int((Wide(hi)-lo)*(Int(1)<<21)/scale);
        bool splitx=b-a>=2&&(hi-lo<2||dx>=dt);
        if(splitx){
            Int m=(a+b)/2;
            return rectangle(tail,a,m,lo,hi,rest,len,depth+1)&&rectangle(tail,m,b,lo,hi,rest,len,depth+1);
        }
        require(hi-lo>=2);
        Int m=(lo+hi)/2;
        return rectangle(tail,a,b,lo,m,rest,len,depth+1)&&rectangle(tail,a,b,m,hi,rest,len,depth+1);
    }
    bool slab(int job){
        state=job%5;int i=job/5;
        bool tail=i==c.N;
        Int a=tail?0:c.q[i],b=tail?ceilquot(Q,65*Q):(i+1==c.N?65*Q:c.q[i+1]);
        Pending start[512];int len=c.M*(2*c.R-1);
        for(int j=0;j<len;j++)start[j]={j,0};
        for(bool f:{false,true}){
            fold=f;
            if(!rectangle(tail,a,b,0,Q,start,len,0))return false;
        }
        return true;
    }
};
int main(int argc,char**argv){
    if(argc!=2&&argc!=4){std::cerr<<"walk table.txt [start stop]\n";return 2;}
    Certificate c(argv[1]);
    int start=0,stop=5*(c.N+1);
    if(argc==4){start=std::stoi(argv[2]);stop=std::stoi(argv[3]);}
    require(0<=start&&start<stop&&stop<=5*(c.N+1));
    std::cout<<"Q "<<Q<<" ln2 from "<<L.lo<<" to "<<L.hi<<" alpha "<<c.alpha<<" rho "<<c.rho
             <<" knots "<<c.N<<" b "<<c.M<<" g "<<c.G<<" rays "<<c.R<<" m "<<c.m[0]<<" "<<c.m[1]<<std::endl;
    Int cells=0,planes=0,trials=0;
    int passed=0;
    #pragma omp parallel for schedule(dynamic,1) reduction(+:cells,planes,trials,passed)
    for(int i=start;i<stop;i++){
        Work w(c);
        bool ok=w.slab(i);
        cells+=w.calls;planes+=w.planes;trials+=w.trials;
        if(ok)++passed;
        #pragma omp critical
        std::cout<<"slab "<<i/5<<" history "<<i%5<<" job "<<i<<" "<<(ok?"ok":"FAIL")<<" cells "<<w.calls<<" planes "<<w.planes
                 <<" samples "<<w.trials<<" cpu "<<std::clock()/double(CLOCKS_PER_SEC)<<std::endl;
    }
    std::cout<<passed<<" slabs "<<cells<<" cells "<<planes<<" planes "<<trials<<" samples"<<std::endl;
    if(passed!=stop-start){std::cout<<"FAIL\n";return 1;}
    std::cout<<(passed==5*(c.N+1)?"ALL SLABS VERIFIED":"PARTIAL CHECK")<<std::endl;
    return 0;
}
