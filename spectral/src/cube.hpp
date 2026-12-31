#pragma once
// A fixed-centre cube. Entries give the source piece at each destination slot.
// Corner slot numbers are (+/- axis) mod 3, with the sign alternating between
// the two tetrads. Edge slots are in cyclic order after their missing axis.
// In these frames every quarter turn flips the four affected edges.
#include <algorithm>
#include <array>
#include <bit>
#include <cassert>
#include <chrono>
#include <cstdint>
#include <cstdio>
#include <cstdlib>
#include <cstring>
#include <string>
#include <vector>
#include <random>
#include <thread>
#include <atomic>
#include <stdexcept>
namespace rb {
using std::array;
using std::vector;
using u8=uint8_t;
using u16=uint16_t;
using u32=uint32_t;
using u64=uint64_t;
using Corners=array<u8,8>;
using Edges=array<u8,12>;
using Word=std::vector<u8>;
struct Cube {
    Corners c{0,1,2,3,4,5,6,7};
    Edges e{0,1,2,3,4,5,6,7,8,9,10,11};
    bool operator==(const Cube&) const = default;
    Cube operator*(const Cube& b) const {
        Cube z;
        for(int i=0;i<8;++i) z.c[i]=(c[b.c[i]&7]+(b.c[i]&24))%24;
        for(int i=0;i<12;++i) z.e[i]=e[b.e[i]&15]^(b.e[i]&16);
        return z;
    }
    Cube inv() const {
        Cube z;
        for(int i=0;i<8;++i) z.c[c[i]&7]=i+(24-(c[i]&24))%24;
        for(int i=0;i<12;++i) z.e[e[i]&15]=i+(e[i]&16);
        return z;
    }
};
constexpr int parity(unsigned k){return std::popcount(k)&1;}
constexpr int cid(int bits){return (bits&3)+4*parity(bits);}
constexpr int cgeo(int i){return (i&3)+4*parity(i);}
constexpr int eid(int a,int bits){return a*4+((bits>>((a+1)%3))&1)+2*((bits>>((a+2)%3))&1);}
constexpr int egeo(int i){int a=i/4;return ((i&1)<<((a+1)%3))|((i>>1&1)<<((a+2)%3));}
constexpr int pm(int p){return 1-2*p;}
struct Spatial {
    array<int,3> p;
    int flip;
    int map(int b) const {
        int y=flip;
        for(int a=0;a<3;++a) y^=((b>>a)&1)<<p[a];
        return y;
    }
    int edge(int i) const {return eid(p[i/4],map(egeo(i)));}
    int corner(int i) const {return cid(map(cgeo(i)));}
    int sign() const {return (p[1]==(p[0]+1)%3?1:-1)*pm(parity(flip));}
    Corners transformC(const Corners& c) const {
        Corners d;
        for(int i=0;i<8;++i){
            int j=corner(i), k=corner(c[i]&7);
            int rot=(12+sign()*(c[i]>>3)+(pm(j/4)-pm(k/4))*p[0])%3;
            d[j]=k+8*rot;
        }
        return d;
    }
    Edges transformE(const Edges& e) const {
        Edges d;
        for(int i=0;i<12;++i) d[edge(i)]=edge(e[i]&15)+(e[i]&16);
        return d;
    }
    Cube transform(const Cube& x) const {return {transformC(x.c),transformE(x.e)};}
};
inline array<Cube,18> move;
inline array<Spatial,48> spatial;
inline array<int,48> isym;
inline int im(int m){return m/3*3+2-m%3;}
inline const char *faces="RLUDFB";
inline std::string notation(const Word& w){
    std::string s;
    for(int m:w){
        if(s.size()) s+=' ';
        s+=faces[m/3];
        if(m%3==1) s+='2';
        if(m%3==2) s+='\'';
    }
    return s;
}
inline Cube eval(const Word& w,Cube x={}){
    for(int m:w) x=x*move.at(m);
    return x;
}
inline void init_cube(){
    int n=0;
    array<int,3> ar{0,1,2};
    do {for(int b=0;b<8;++b) spatial[n++]={ar,b};}
    while(std::next_permutation(ar.begin(),ar.end()));
    for(int i=0;i<48;++i)for(int j=0;j<48;++j){
        bool ok=true; for(int k=0;k<8;++k) ok&=spatial[i].map(spatial[j].map(k))==k;
        if(ok) isym[i]=j;
    }
    for(int f=0;f<6;++f){
        int a=f/2, b=(a+1)%3, c=(a+2)%3;
        Spatial s{{0,1,2},1<<((f&1)?b:c)};
        std::swap(s.p[b],s.p[c]);
        Cube t;
        for(int i=0;i<8;++i) if((cgeo(i)>>a&1)==(f&1)){
            int j=s.corner(i);
            t.c[j]=i+8*((12+(pm(j/4)-pm(i/4))*a)%3);
        }
        for(int i=0;i<12;++i) if(i/4!=a && (egeo(i)>>a&1)==(f&1)) t.e[s.edge(i)]=i+16;
        move[3*f]=t;move[3*f+1]=t*t;move[3*f+2]=t*t*t;
        assert(t*t*t*t==Cube{} && t*t!=Cube{});
    }
    for(auto& s:spatial)for(auto& y:move){
        Cube z=s.transform(y);
        assert(std::find(move.begin(),move.end(),z)!=move.end());
    }
}
template<class RNG> Cube uniform_cube(RNG &rng){
    Cube c;
    int p=0,v=0;
    for(int i=1;i<8;++i){int j=rng(i+1);std::swap(c.c[i],c.c[j]);p^=(i!=j);}
    for(int i=1;i<12;++i){int j=rng(i+1);std::swap(c.e[i],c.e[j]);p^=(i!=j);}
    if(p)std::swap(c.e[0],c.e[1]);
    for(int i=0;i<7;++i){unsigned t=rng(3); c.c[i]+=8*t;v+=t;}
    c.c[7]+=8*((21-v)%3);
    v=0;
    for(int i=0;i<11;++i){unsigned t=rng(2);c.e[i]+=16*t;v^=t;}
    c.e[11]+=16*v;
    return c;
}
struct RNG {
    std::mt19937_64 g;
    RNG(u64 s):g(s){}
    u64 operator()(u64 n){u64 a=-n%n,r;do r=g();while(r<a);return r%n;}
};
template<class F> void parallel_for(int count,int nt,F fn){
    std::atomic_int next(0);
    std::vector<std::thread> pool;
    for(int t=0;t<nt;++t) pool.emplace_back([&,t]{
        for(int i;(i=next.fetch_add(1))<count;) fn(i,t);
    });
    for(auto &p:pool) p.join();
}
inline double now(){using namespace std::chrono;return duration<double>(steady_clock::now().time_since_epoch()).count();}
constexpr bool allowed(int prev,int m){
    return prev<0 || prev/6!=m/6 || (prev/3%2==0 && m/3%2==1);
}
inline bool normal(const Word& w){
    for(int i=1;i<(int)w.size();++i) if(!allowed(w[i-1],w[i]))return false;
    return true;
}
}
