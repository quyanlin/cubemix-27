#pragma once
#include "fast.hpp"
namespace rb {
// A one-sided membership filter for normal words of lengths 5..9. All cubie
// data are used. Each insertion marks a handful of bits of a single 64-bit word.
inline u64* bloom[10];
inline constexpr int logw[10]={0,0,0,0,0,12,16,20,23,26};
inline u64 mixbits(u64 x){
    x ^= x>>30;x*=0xbf58476d1ce4e5b9ULL;
    x ^= x>>27;x*=0x94d049bb133111ebULL;
    return x^(x>>31);
}
inline u64 statehash(Cube x){
    u64 a,b;u32 c;
    memcpy(&a,x.c.data(),8);memcpy(&b,x.e.data(),8);memcpy(&c,x.e.data()+8,4);
    return mixbits((a*0xd33ad6529425a39bULL)^std::rotl(b*0x16711a94a55794d9ULL,23)^(c*0xe30089049ad510d5ULL));
}
inline u64 flags(u64 k){
    return (1ULL<<(k&63))|(1ULL<<((k>>6)&63))|(1ULL<<((k>>12)&63))|(1ULL<<((k>>18)&63))|(1ULL<<((k>>24)&63));
}
inline u64 bucket(u64 k,int d){return k>>(64-logw[d]);}
inline bool maybe(Pos x,int d){
    auto c=ct[cindex(x.c)];
    auto h=statehash(spatial[c.sym].transform(x.decode()));
    auto m=flags(h);
    return (bloom[d][bucket(h,d)]&m)==m;
}
inline void read_bloom(){
    for(int d=5;d<=9;++d){
        u64 size=8ULL<<logw[d];
        bloom[d]=(u64*)mem(size);
        read_file("work/filter"+std::to_string(d),bloom[d],size);
    }
    RNG r(492575);
    for(int i=0;i<200000;++i){
        Cube x;int p=-1;
        for(int d=1;d<=9;++d){
            int m;do m=r(18);while(!allowed(p,m));
            x=x*move[m];p=m;
            if(d>=5){
                assert(maybe(Pos::encode(x),d));
                assert(maybe(Pos::encode(x.inv()),d));
            }
        }
    }
}
}
