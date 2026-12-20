// Interval primitives for the compression certificate, in units of 2^(-42).
// C++17 on a target with signed __int128. Use -ftrapv for signed overflow.
#pragma once
#include <cstdint>
#include <utility>
#include <cstdio>
#include <cstdlib>
#include <algorithm>
using Int=int64_t;
using Wide=__int128;
constexpr Int Q=Int(1)<<42;
constexpr Int HALF=Q/2;
inline void require(bool f){
    if(!f){std::fprintf(stderr,"arithmetic or certificate failure\n");std::abort();}
}
inline Int narrow(Wide n){
    require(-4096*Wide(Q)<n && n<4096*Wide(Q));
    return Int(n);
}
inline Int down(Int x,Int y){
    Wide a=Wide(x)*y;
    return narrow(a<0?-((-a+Q-1)/Q):a/Q);
}
inline Int up(Int x,Int y){return -down(-x,y);}
inline Int quotient(Int x,Int y){ // round toward -infinity
    require(y>0);
    Wide a=Wide(x)*Q;
    return narrow(a<0?-((-a+y-1)/y):a/y);
}
inline Int ceilquot(Int x,Int y){return -quotient(-x,y);}
struct Bounds{Int lo,hi;};
inline Bounds ln_core(Int x){
    require(Q<=x&&x<=2*Q);
    Int a=quotient(x-Q,x+Q), b=ceilquot(x-Q,x+Q);
    Int c=down(a,a),d=up(b,b);
    Int l=0,r=0;
    // atanh(x) via the odd powers through degree 29.
    for(Int i=1;i<31;i+=2){
        l+=a/i; r+=(b+i-1)/i;
        a=down(a,c);b=up(b,d);
    }
    // tail <= (2/31)(1/3)^31 / (1-1/9) < 1/Q
    return {2*l,2*r+1};
}
const Bounds L=ln_core(2*Q);
inline Bounds logN(Int x){
    require(0<x&&x<=2*Q);
    Int n=0;
    while(x<Q){x*=2;++n;}
    Bounds a=ln_core(x);
    return {a.lo-n*L.hi,a.hi-n*L.lo};
}
inline Int logB(Int x, bool upper){
    if(x==Q)return 0;
    auto p=logN(x);
    return upper?ceilquot(p.hi,x<Q?L.hi:L.lo):quotient(p.lo,x<Q?L.lo:L.hi);
}
inline Int power2(Int x,bool upper){
    require(x<=2*Q);
    if(x<=-42*Q)return upper?1:0;
    Int n= (x>=0?x/Q:-((-x+Q-1)/Q));
    Int f=x-n*Q;
    Int a=upper?up(f,L.hi):down(f,L.lo);
    Int s=Q,v=Q;
    for(Int i=1;i<=16;i++){
        v=upper?(up(v,a)+i-1)/i:down(v,a)/i;
        s+=v;
    }
    if(upper)++s; // Taylor remainder <= 2/17! < 1/Q
    if(n>=0)return s<<n;
    return (s+(upper?(Int(1)<<(-n))-1:0))>>(-n);
}
inline Int power(Int x,Int a,bool upper){
    if(!x)return 0;
    require(x<=2*Q&&0<a&&a<Q);
    Int t=logB(x,upper);
    return power2(upper?up(t,a):down(t,a),upper);
}
// A(p)=-(1-p)ln(1-p)/p, extended by its limits.
inline Int hbar(Int x,bool upper){
    require(0<=x&&x<=Q);
    if(x==Q)return 0;
    if(x<Q/1024){
        // 1-sum_{j>=1} x^j/[j(j+1)], coefficients from j=2 sum to 1/2
        return upper?Q-x/2:Q-(x+1)/2-(up(x,x)+1)/2;
    }
    Bounds z=logN(Q-x);
    return upper?ceilquot(up(Q-x,-z.lo),x):quotient(down(Q-x,-z.hi),x);
}
