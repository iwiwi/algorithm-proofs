// Independent replay of the interval witnesses. This code consumes rectangles,
// successful multipliers and feasible lower allowances from the first proof.
// It has its own parser, coverage test, interval arithmetic and interpolation.
// Compile with signed overflow, shift, division and bounds checks.
#pragma once
#include <algorithm>
#include <array>
#include <bitset>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <fstream>
#include <limits>
#include <memory>
#include <vector>
namespace replay {
using std::max;
using std::min;
using I = std::int64_t;
using H = __int128;
constexpr int bits = 55;
constexpr I one = I(1)<<bits;
constexpr I unit = I(1)<<42;
constexpr I step = one/unit;
constexpr I half = one/2;
[[noreturn]] void fail(int line, const char* expr) {
    std::fprintf(stderr,"second checker failed at line %d (%s)\n",line,expr);
    std::abort();
}
#define VERIFY(x) do{if(!(x)) ::replay::fail(__LINE__,#x);}while(0)

inline I integer(H x) {
    VERIFY(x>=std::numeric_limits<I>::min() && x<=std::numeric_limits<I>::max());
    return I(x);
}
// Floor of x*y. The inputs and output are in units of 2^(-55).
inline I mul(I x,I y) {
    const H a=H(x)*y;
    return integer(a>=0 ? a>>bits : -1-((-1-a)>>bits));
}
inline I Mul(I x,I y) {return -mul(x,-y);}
inline I div(I x,I y) {
    VERIFY(y>0);
    const H a=H(x)*one;
    return integer(a>=0 ? a/y : -1-((-1-a)/y));
}
inline I Div(I x,I y) {return -div(-x,y);}
inline I dn(I x,I y) {
    VERIFY(y>0);
    return x>=0 ? x/y : -1-((-1-x)/y);
}
inline I upInt(I x,I y) {return -dn(-x,y);}
inline I mid(I x) {return x*step;}
struct Pair { I low,high; };

// For 1 <= x <= 2, z=(x-1)/(x+1) lies in [0,1/3].
// Evaluate the polynomial in z^2 from its highest term.
// The omitted tail after degree 39 is smaller than 2^(-55).
inline Pair series(I x) {
    VERIFY(one<=x && x<=2*one);
    I a=div(x-one,x+one), b=Div(x-one,x+one);
    I aa=mul(a,a), bb=Mul(b,b);
    I p=0, q=0;
    for(I j=39;j>=1;j-=2) {
        p=one/j+mul(aa,p);
        q=(one+j-1)/j+Mul(bb,q);
    }
    return {mul(2*a,p),Mul(2*b,q)+1};
}
const Pair ell=series(2*one);
inline Pair log(I x) {
    VERIFY(x>0 && x<=2*one);
    if(x==one) return {0,0};
    const int n=std::max(0,__builtin_clzll(x)-(63-bits));
    Pair b=series(x<<n);
    return {b.low-n*ell.high,b.high-n*ell.low};
}
inline I logLower(I x) {
    Pair b=log(x);
    return div(b.low,b.low<0?ell.low:ell.high);
}
inline I logUpper(I x) {
    Pair b=log(x);
    return Div(b.high,b.high>0?ell.low:ell.high);
}
// Split the binary exponent into an integer part and [0,1).
// Horner expansion through degree 20 with error below 2 / 21!.
inline I exp2(I x,bool high) {
    VERIFY(x<=2*one);
    if(x<=-bits*one) return high?1:0;
    I k=dn(x,one), f=x-k*one;
    I w=high?Mul(f,ell.high):mul(f,ell.low), s=one;
    for(I j=20;j>0;--j)
        s=one+(high ? (Mul(w,s)+j-1)/j : mul(w,s)/j);
    if(high && f>0) ++s;
    if(k>=0) return s<<k;
    I d=I(1)<<(-k);
    return (s+(high?d-1:0))>>(-k);
}
inline I pow(I x,I a,bool high) {
    if(!x) return 0;
    VERIFY(a>0 && a<one);
    return exp2(high ? Mul(a,logUpper(x)) : mul(a,logLower(x)), high);
}
// A(p) = -(1-p) ln(1-p)/p on [0,1/2].
// For p <= 1/16 truncate the series after p^14, using p^15 < 2^(-55).
inline Pair bar(I p) {
    VERIFY(p>=0 && p<=half);
    if(!p) return {one,one};
    if(p<=one/16) {
        I l=0,h=0;
        for(I j=14;j>=1;j--) {
            I v=j*(j+1);
            l=mul(p,l+one/v);
            h=Mul(p,h+(one+v-1)/v);
        }
        return {one-h-1,one-l};
    }
    Pair b=log(one-p);
    return {div(-Mul(one-p,b.high),p),Div(-mul(one-p,b.low),p)};
}
template<size_t N> using Grid = std::array<I,N>;
struct Data {
    Grid<240> x;
    Grid<40> b;
    Grid<12> g;
    Grid<4> k;
    I alpha,rho;
    Pair m[5];
    std::vector<I> values;
    static I read(std::istream& f) {
        I v;
        VERIFY(f>>v);
        return mid(v);
    }
    template<size_t N> static void grid(std::istream& f,Grid<N>& v, I l,I h) {
        for(size_t i=0;i<N;++i) {
            v[i]=read(f);
            VERIFY((i==0 ? v[0]==l : v[i]>v[i-1]) && v[i]<=h);
        }
    }
    explicit Data(const char* file) {
        std::ifstream f(file);
        for(I v: {240LL,40LL,12LL,3518437208883LL,4096270151698LL,
                   4LL,4323911652122LL,4360821545986LL}) VERIFY(read(f)==mid(v));
        alpha=mid(3518437208883LL);
        rho=mid(4096270151698LL);
        I m0=mid(4323911652122LL), m1=mid(4360821545986LL);
        m[0]={m0,m0}; m[1]={m1,m1}; m[2]={one,one};
        m[3]={div(one,m1),Div(one,m1)};
        m[4]={div(one,m0),Div(one,m0)};
        grid(f,x,one,64*one); VERIFY(x.back()==64*one);
        grid(f,b,0,32*one); grid(f,g,0,2*one); grid(f,k,0,2*one);
        values.resize(4032000);
        for(auto &u:values) {
            u=read(f); VERIFY(u>0 && u<8*one);
        }
        f>>std::ws;
        VERIFY(f.eof());
    }
    I entry(int s,int i,int k,int b,int g) const {
        size_t j=((((s*240+i)*7+k)*40+b)*12+g);
        VERIFY(j<values.size());
        return values[j];
    }
};
std::unique_ptr<Data> raw;
inline const Data& data() {return *raw;}
inline void initialize(const char* path) {
    raw=std::make_unique<Data>(path);
}

// Linear interpolation in the logarithmic coordinate, including the endpoints.
struct Point {
    int j;
    I f0,f1;
    void set(I x) {
        const auto &t=data().x;
        x=std::clamp<I>(x,t.front(),t.back());
        j=int(std::lower_bound(t.begin()+1,t.end(),x)-t.begin())-1;
        f0=div(x-t[j],t[j+1]-t[j]);
        f1=Div(x-t[j],t[j+1]-t[j]);
    }
    I bound(int s,int k,int b,int g,bool high) const {
        I a=data().entry(s,j,k,b,g), d=data().entry(s,j+1,k,b,g)-a;
        return a+(high ? Mul(d,d<0 ? f0:f1) : mul(d,d<0 ? f1:f0));
    }
};
struct Span {
    int state;
    Point a,b;
    void set(int s,I lo,I hi) {
        VERIFY(lo<=hi && s>=0 && s<=4);
        state=s; a.set(lo); b.set(hi);
    }
    I bound(int k,int y,int g,bool high) const {
        auto op=[=](I l,I r){return high ? max(l,r) : min(l,r);};
        I v=op(a.bound(state,k,y,g,high),b.bound(state,k,y,g,high));
        for(int i=a.j+1;i<=b.j;i++) v=op(v,data().entry(state,i,k,y,g));
        return v;
    }
};

using Mask=std::bitset<280>;
struct Domain {
    bool reflect,tail;
    I a,b,t,u;
    Mask rows;
};
struct Rectangle {
    int s;
    I t0,t1, p0,p1, x0,x1, y0,y1, bar0,bar1, k0,k1;
    bool reflect,tail;
    Span parent;
    void set(int state,const Domain &d) {
        s=state; t0=d.t; t1=d.u; tail=d.tail; reflect=d.reflect;
        if(tail) {
            y0=d.a; y1=d.b; x0=x1=65*one; p0=0; p1=1;
        } else {
            x0=d.a; x1=d.b;
            y0=div(one,x1); y1=Div(one,x0);
            p0=exp2(-x1,false); p1=min(half,exp2(-x0,true));
        }
        VERIFY(0<=p0 && p0<=p1 && p1<=half);
    }
    void setup() {
        bar0=bar(p1).low; bar1=bar(p0).high;
        k0=div(y0,ell.high+Mul(y0,bar1));
        k1=Div(y1,ell.low+mul(y1,bar0));
        parent.set(s,x0,x1);
    }
    // Lower bounds on x ln x, D(x,y), and phi(v)/|v| for a signed v.
    static I ent(I x) {return x>0 ? mul(x,log(x).low) : 0;}
    static I rel(I x,I y) {return max<I>(0,ent(x)-Mul(x,log(y).high)-x+y);}
    static I ratio(I v) {
        I a=std::abs(v);
        if(a<one/128) {
            // The coefficient of a^j is 1/(j(j+1)) with alternating
            // signs for v>0 and all positive signs for v<0. The
            // remainder after an even number of terms is nonnegative.
            I l=a,h=a,b=0;
            for(I j=1;j<=8;++j) {
                I d=j*(j+1);
                b+=v<0 || (j&1) ? l/d : -((h+d-1)/d);
                l=mul(l,a);
                h=Mul(h,a);
            }
            return max<I>(0,b);
        }
        return max<I>(0,div(ent(one+v)-v,a));
    }
    I cost() const {
        if(t0+p0<=one && t1+p1>=one) return 0;
        bool below=t1+p1<one;
        I t=below?t1:t0, p=below?p1:p0;
        I r=one-t, gap=std::abs(r-p);
        I a=mul(k0,rel(r,p));
        I u=ent(r)-r+p0;
        I w=mul(ell.low,r)+mul(u,u<0?y1:y0);
        if(w>0) a=max(a,div(w,ell.high+Mul(y1,bar1)));
        I b=mul(k0,rel(t,one-p));
        I z=div(mul(p0,gap),Mul(one-p0,one-p0));
        VERIFY(z>=0 && z<=one);
        I c=mul(k0,mul(gap,ratio(below?z:-z)));
        return b+(a+c)/2;
    }
};
// Use the first checker's feasible price budgets as witness data only.
// All fields are converted to units of 2^(-55).
struct Allowance { I z,F,G,K,P; };

struct Choice {
    int i;
    I f;
    template<size_t N> Choice(const Grid<N>& grid,I cap) {
        VERIFY(cap>=0);
        cap=std::min(grid.back(),cap);
        i=0;
        while(i+2<int(N) && grid[i+1]<=cap) ++i;
        I width=grid[i+1]-grid[i];
        f=mid(div(cap-grid[i],width)/step);
        VERIFY(0<=f && f<=one && f%step==0);
        VERIFY(H(f)*width <= H(cap-grid[i])*one);
    }
    I mix(I a,I b) const {return a+Mul(f,b-a);}
};
struct Port {
    Span x;
    Allowance v;
    I w,c0,c1;
    std::array<I,4*40*12> cache;
    std::array<std::uint64_t,4*40*12> fresh{};
    std::uint64_t id=0;
    static I weightBound(const Rectangle& a,bool right) {
        I u, z;
        if(right) {
            // Work in the density coordinate before folding.
            if(mul(a.p0,one+a.t0)>=half) u=one+a.t0;
            else if(Mul(a.p0,one+a.t1)<=half) u=one+a.t1;
            else return Div(one/4,mul(a.p0,one-a.p0));
            z=Div(Mul(u,one-mul(u,a.p0)),one-a.p0);
        } else {
            u=one-a.t0;
            z=Div(Mul(u,one-mul(u,a.p1)),one-a.p1);
        }
        return min(2*one,z);
    }
    static I entropyBound(const Rectangle& a,I l,I h) {
        if(l==0) return 0;
        // Evaluate the two possible minima of the complement ratio.
        I b=min(div(one-a.p0,one-mul(l,a.p0)),div(one-a.p1,one-mul(l,a.p1)));
        I diff=bar(min(half,Mul(a.p1,h))).low-a.bar1;
        auto endpoint=[&](I t) {
            I d=diff-log(t).high;
            return mul(pow(t,one-data().alpha,false),max<I>(0,one+mul(d,d<0?a.k1:a.k0)));
        };
        return mul(pow(b,data().alpha,false),min(endpoint(l),endpoint(h)));
    }
    void set(const Rectangle& a,bool right,Allowance price) {
        ++id; v=price;
        VERIFY(v.z>=0 && v.z<=one && min({v.F,v.G,v.K,v.P})>=0);
        VERIFY(v.z<=(right?a.t0:div(mul(a.t0,a.p0),one-a.p0)));
        I l=right?one+a.t0:one-a.t1;
        I h=right?one+a.t1:one-a.t0;
        if(right && a.p1>one/4) l=min(l,div(one,a.p1)-one-a.t1);
        if(right && a.p0>one/4) h=min(h,Div(one,a.p0)-one-a.t0);
        VERIFY(0<=l && l<=h && h<=one*2);
        bool flip=right && a.reflect;
        int child=std::clamp(a.s+(right?1:-1),0,4);
        x.set(flip ? 4-child : child,
            a.tail || !h ? 64*one : min(64*one,a.x0-logUpper(h)),
            a.tail || !l ? 64*one : a.x1-logLower(l));
        I m=data().m[right?4-a.s:a.s].high;
        w=upInt(Mul(m,pow(weightBound(a,right),data().alpha,true)),2);
        I F=div(entropyBound(a,l,h),m);
        I z=v.z, d=one+z, zz0=mul(d,d), zz1=Mul(d,d);
        I lambda=max<I>(0,logLower(d+mul(z,one-z)/8));
        VERIFY(v.F<=F);
        VERIFY(v.G<=mul(F,lambda));
        VERIFY(v.K<=mul(F,z+div(4*z,zz1))/5);
        VERIFY(v.P<=div(mul(mul(F,data().rho),z),Mul(d,ell.high)));
        c0=div(4*(zz0-one),3*(zz0+4*one));
        c1=Div(4*(zz1-one),3*(zz1+4*one));
        if(right && !flip) {I t=c0; c0=one-c1; c1=one-t;}
        VERIFY(0<=c0 && c0<=c1 && c1<=one);
    }

    I value(int k,int b,int g) {
        int i=(k*40+b)*12+g;
        VERIFY(i>=0 && i<int(cache.size()));
        if(fresh[i]==id) return cache[i];
        I u=x.bound(k,b,g,true);
        if(k) {
            I d=x.bound(k+3,b,g,true)-u;
            u+=Mul(d,d<0?c0:c1);
        }
        fresh[i]=id;
        return cache[i]=u;
    }
    // The first calculation chose multiples of 2^(-42) below its
    // allowances. We can use the same feasible convex combinations.
    static I cap(I x,I y) {return mid(mul(x,y)/step);}
    I weighted(I rb,I k,I u) {
        Choice b(data().b,cap(v.F,rb+u));
        Choice g(data().g,cap(v.G,u)+cap(v.P,k));
        Choice t(data().k,cap(v.K,u));
        auto atB=[&](int i,int j) {
            I a=value(i,j,g.i);
            return g.f ? g.mix(a,value(i,j,g.i+1)):a;
        };
        auto atK=[&](int i) {
            I a=atB(i,b.i);
            return b.f ? b.mix(a,atB(i,b.i+1)):a;
        };
        I a=atK(t.i);
        return Mul(w,t.f ? t.mix(a,atK(t.i+1)):a);
    }
    I tailCost(I rb,I xi) const {
        Choice b(data().b,cap(v.F,rb));
        I best=64*one;
        for(int i=0;i<7;i++) for(int j=0;j<12;j++) {
            I y=b.mix(x.bound(i,b.i,j,true),x.bound(i,b.i+1,j,true));
            I s=5*data().k[i<4?i:i-3];
            I fee=Mul(xi,Mul(ell.high,data().g[j])+upInt(s,2));
            best=min(best,y+fee);
        }
        VERIFY(best<64*one);
        return Mul(w,best);
    }
};
struct Validator {
    std::vector<Domain> todo;
    Domain now{};
    int state=-1;
    bool initialized=false;
    Rectangle a;
    I A,B,Icost;
    Port son[2];
    Allowance rates[2];
    I tests=0, boxes=0;
    void start(int i) {
        VERIFY(state<0 && i>=0 && i<1205);
        state=i%5;
        int j=i/5;
        Mask all;
        all.set();
        I l=j<240?data().x[j]:0;
        I h=j<239?data().x[j+1]:(j==239 ? 65*one : mid((unit+64)/65));
        // Stack order is the reverse of the incoming proof trace.
        for(bool f:{true,false}) todo.push_back({f,j==240,l,h,0,one,all});
    }
    void enter(int s,bool fold,bool tail,I l,I h,I t,I u) {
        VERIFY(now.rows.none() && !todo.empty());
        now=todo.back(); todo.pop_back();
        VERIFY(s==state && fold==now.reflect && tail==now.tail);
        VERIFY(mid(l)==now.a && mid(h)==now.b && mid(t)==now.t && mid(u)==now.u);
        ++boxes;
        initialized=false;
        a.set(state,now);
    }
    void prune() {
        VERIFY(now.reflect ? Mul(a.p1,one+a.t1)<half : mul(a.p0,one+a.t0)>half);
        now.rows.reset();
    }
    void hints(Allowance l,Allowance r) {rates[0]=l; rates[1]=r;}
    void setup() {
        a.setup();
        for(int i=0;i<2;i++) son[i].set(a,i!=0,rates[i]);
        A=mul(a.k0,mul(ell.low,a.t0));
        Icost=a.cost();
        I d=2*one-rates[0].z-rates[1].z;
        B=one-Icost-A+upInt(Mul(Mul(a.t1,a.k1),d),128);
        VERIFY(A>=0 && Icost>=0 && B>=0);
        initialized=true;
    }
    void accept(int row,I trial) {
        VERIFY(row>=0 && row<280 && now.rows[row]);
        if(!initialized) setup();
        int i=row/40, j=row%40;
        I b=data().b[j];
        I base=64*one;
        for(int g=0;g<12;g++) {
            I low=a.parent.bound(i,j,g,false);
            base=min(base,low+mul(A,data().g[g]));
        }
        VERIFY(base<64*one);
        I rhs=mul(data().rho,base+mul(b,Icost));
        I rb=Port::cap(data().rho,b);
        I lhs;
        if(trial<0) {
            VERIFY(trial==-1 && now.tail);
            I xi=Div(a.y1,mul(ell.low,one-a.y1));
            lhs=son[0].tailCost(rb,xi)+son[1].tailCost(rb,xi);
        } else {
            VERIFY(trial<=9*unit);
            I k=data().k[i<4?i:i-3], u=mid(trial);
            lhs=Mul(B,u)+son[0].weighted(rb,i<4?k:4*k,u)+son[1].weighted(rb,i<4?4*k:k,u);
        }
        if(lhs>rhs) std::fprintf(stderr,"state %d box [%ld,%ld,%ld,%ld] fold %d tail %d, box %lld row %d trial %lld gap %lld\n",
            state,long(now.a/step),long(now.b/step),long(now.t/step),long(now.u/step),int(now.reflect),int(now.tail),
            (long long)boxes,row,(long long)trial,(long long)(lhs-rhs));
        VERIFY(lhs<=rhs);
        now.rows.reset(row);
        ++tests;
    }
    void split(bool alongX,I v) {
        VERIFY(now.rows.any());
        Domain l=now,r=now;
        if(alongX) {
            VERIFY(now.a<mid(v) && mid(v)<now.b);
            l.b=r.a=mid(v);
        } else {
            VERIFY(now.t<mid(v) && mid(v)<now.u);
            l.u=r.t=mid(v);
        }
        todo.push_back(r); todo.push_back(l);
        now.rows.reset();
    }
    void finish(I n) const {
        VERIFY(state>=0 && now.rows.none() && todo.empty() && tests>=280 && boxes==n);
    }
};
#undef VERIFY
} // namespace replay

