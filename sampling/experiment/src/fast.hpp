#pragma once
#include "coord.hpp"
#include <arm_neon.h>
#include <memory>
namespace rb {
using V=uint8x16_t;
using V8=uint8x8_t;
struct Pos {
    V e; V8 c;
    static Pos encode(const Cube& a){
        Edges e=a.e;return {vcombine_u8(vld1_u8(e.data()),vreinterpret_u8_u32(vcreate_u32(u32(e[8])+(u32(e[9])<<8)+(u32(e[10])<<16)+(u32(e[11])<<24)))),vld1_u8(a.c.data())};
    }
    Cube decode() const{
        Cube a;vst1_u8(a.c.data(),c);
        u8 b[16];vst1q_u8(b,e);memcpy(a.e.data(),b,12);
        return a;
    }
};
struct Post {
    V perm,flip; V8 cp,rot;
    inline Pos operator()(Pos a) const {
        V8 c0=vadd_u8(vtbl1_u8(a.c,cp),rot);
        V8 c=vsub_u8(c0,vand_u8(vcge_u8(c0,vdup_n_u8(24)),vdup_n_u8(24)));
        return {veorq_u8(vqtbl1q_u8(a.e,perm),flip),c};
    }
};
struct Pre {
    uint8x16x2_t e,c;
    inline Pos operator()(Pos a) const {
        return {vqtbl2q_u8(e,a.e),vqtbl2_u8(c,a.c)};
    }
};
struct ETrans {
    V pos, trit;
};
inline Post post[18];
inline Pre pre[18];
inline ETrans etrans[48];
inline void init_fast(){
    init_coords();
    check_coords();
    for(int m=0;m<18;++m){
        Pos b=Pos::encode(move[m]);
        post[m]={vandq_u8(b.e,vdupq_n_u8(15)),vandq_u8(b.e,vdupq_n_u8(16)),vand_u8(b.c,vdup_n_u8(7)),vand_u8(b.c,vdup_n_u8(24))};
        auto &t=move[im(m)];
        u8 e[32]={},c[32]={};
        for(int j=0;j<32;++j){
            if((j&15)<12)e[j]=t.e[j&15]^(j&16);
            c[j]=(t.c[j&7]+(j&24))%24;
        }
        pre[m]={vld1q_u8_x2(e),vld1q_u8_x2(c)};
    }
    for(int s=0;s<48;++s){
        u8 p[16]={},a[16]={};
        for(int i=0;i<12;++i){
            p[i+i/6*2]=spatial[isym[s]].edge(i);
            a[i]=spatial[s].p[i/4];
        }
        etrans[s]={vld1q_u8(p),vld1q_u8(a)};
    }
}
inline int cindex(V8 c){
    const V8 wt={1,6,36,216,1,6,36,0};
    auto x=vdot_u32(vdup_n_u32(0),vshr_n_u8(c,2),wt);
    return vget_lane_u32(x,0)+1296*vget_lane_u32(x,1);
}
inline int eindex(V e,int sym){
    auto &t=etrans[sym];
    V p=vqtbl1q_u8(e,t.pos);
    V w=vqtbl1q_u8(t.trit,vandq_u8(p,vdupq_n_u8(15)));
    const V wt={1,3,9,27,81,243,0,0,1,3,9,27,81,243,0,0};
    uint32x4_t q=vdotq_u32(vdupq_n_u32(0),w,wt);
    uint32x2_t x=vpadd_u32(vget_low_u32(q),vget_high_u32(q));
    const V mask={1,2,4,8,16,32,0,0,1,2,4,8,16,0,0,0};
    V z=vandq_u8(mask,vceqq_u8(vshrq_n_u8(p,4),vdupq_n_u8(1)));
    int o=vaddv_u8(vget_low_u8(z))+64*vaddv_u8(vget_high_u8(z));
    int g=sepL[vget_lane_u32(x,0)]+sepR[vget_lane_u32(x,1)];
    return (g<<11)+o;
}
inline u64 findkey(Pos a){
    auto i=ct[cindex(a.c)];
    return u64(i.row)*NE+eindex(a.e,i.sym);
}
inline void selfcheck_fast(){
    RNG rng(2708723);
    for(int t=0;t<200000;++t){
        Cube x=uniform_cube(rng);int m=rng(18);auto p=Pos::encode(x);
        assert(p.decode()==x);
        assert(post[m](p).decode()==x*move[m]);
        assert(pre[m](p).decode()==move[im(m)]*x);
        assert(findkey(p)==key(x));
    }
}
inline constexpr int Dblock=12;
inline u8 *table=nullptr,*fallback=nullptr;
alignas(128) inline u64 lut[256];
inline void read_file(const std::string& path,void* dest,size_t n){
    auto f=fopen(path.c_str(),"rb");
    if(!f || fread(dest,1,n,f)!=n || fgetc(f)!=EOF || fclose(f))throw std::runtime_error("reading "+path);
}
inline u8* mem(size_t n){
    auto a=(u8*)malloc(n);if(!a)throw std::bad_alloc();return a;
}
inline void load(int nt){
    init_fast();selfcheck_fast();
    table=mem(u64(NC)*NE/Dblock);fallback=mem(u64(NC)*NE/512);
    u8 dict[256][Dblock];read_file("work/dict",dict,sizeof(dict));
    for(int i=0;i<256;++i){
        lut[i]=0;
        for(int j=0;j<Dblock;++j)lut[i]|=u64(dict[i][j])<<(4*j);
    }
    read_file("work/fallback",fallback,u64(NC)*NE/512);
    parallel_for(NC,nt,[](int i,int){
        constexpr size_t n=NE/Dblock;
        read_file("work/table/"+std::to_string(i),table+i*n,n);
    });
}
inline u64 probe(Pos a){
    u64 k=findkey(a);
    __builtin_prefetch(table+k/Dblock,0,0);
    return k;
}
inline int rawbound(u64 k){
    return (lut[table[k/Dblock]]>>((k%Dblock)*4))&15;
}
inline int bound(u64 k){
    int t=rawbound(k);return t?t:fallback[k>>9];
}
inline void check_bounds(){
    RNG r(535558);
    for(int i=0;i<40000;++i){
        Cube x;
        for(int j=0;j<=13;++j){
            assert(bound(key(x))<=j);
            assert(bound(key(x.inv()))<=j);
            x=x*move[r(18)];
        }
    }
}
}
