#pragma once
// Scalar implementation of the small NEON subset referenced in fast.hpp.
// Selected on non-ARM hosts via the include path. No vendor headers or SIMD
// libraries are required. Search speed and the order of hash-table ties can
// depend on the platform. The recorded experiments used native ARM NEON.
#include <array>
#include <algorithm>
#include <bit>
#include <cstdint>
#include <cstring>

static_assert(std::endian::native==std::endian::little, "The search table is little endian");
using uint8x8_t=std::array<uint8_t,8>;
using uint8x16_t=std::array<uint8_t,16>;
using uint8x16x2_t=std::array<uint8x16_t,2>;
using uint32x2_t=std::array<uint32_t,2>;
using uint32x4_t=std::array<uint32_t,4>;

inline uint8x8_t vld1_u8(const uint8_t* p){
    uint8x8_t b;std::memcpy(b.data(),p,8);return b;
}
inline uint8x16_t vld1q_u8(const uint8_t* p){
    uint8x16_t b;std::memcpy(b.data(),p,16);return b;
}
inline uint8x16x2_t vld1q_u8_x2(const uint8_t* p){return {vld1q_u8(p),vld1q_u8(p+16)};}
inline void vst1_u8(uint8_t* p,uint8x8_t a){std::memcpy(p,a.data(),8);}
inline void vst1q_u8(uint8_t* p,uint8x16_t a){std::memcpy(p,a.data(),16);}
inline uint32x2_t vcreate_u32(uint64_t a){return std::bit_cast<uint32x2_t>(a);}
inline uint8x8_t vreinterpret_u8_u32(uint32x2_t a){return std::bit_cast<uint8x8_t>(a);}
inline uint8x16_t vcombine_u8(uint8x8_t a,uint8x8_t b){
    uint8x16_t c;vst1_u8(c.data(),a);vst1_u8(c.data()+8,b);return c;
}
inline uint8x8_t vget_low_u8(uint8x16_t a){return vld1_u8(a.data());}
inline uint8x8_t vget_high_u8(uint8x16_t a){return vld1_u8(a.data()+8);}
inline uint32x2_t vget_low_u32(uint32x4_t x){return {x[0],x[1]};}
inline uint32x2_t vget_high_u32(uint32x4_t x){return {x[2],x[3]};}
inline uint32_t vget_lane_u32(uint32x2_t a,int i){return a[i];}
inline uint8x8_t vdup_n_u8(uint8_t a){uint8x8_t b;b.fill(a);return b;}
inline uint8x16_t vdupq_n_u8(uint8_t a){uint8x16_t b;b.fill(a);return b;}
inline uint32x2_t vdup_n_u32(uint32_t a){return {a,a};}
inline uint32x4_t vdupq_n_u32(uint32_t a){return {a,a,a,a};}

inline uint8x8_t vtbl1_u8(uint8x8_t a,uint8x8_t b){for(auto& i:b)i=i<8?a[i]:0;return b;}
inline uint8x16_t vqtbl1q_u8(uint8x16_t a,uint8x16_t b){for(auto& i:b)i=i<16?a[i]:0;return b;}
inline uint8x8_t vqtbl2_u8(const uint8x16x2_t& a,uint8x8_t b){
    for(auto& i:b)i=i<32?a[i/16][i%16]:0;return b;
}
inline uint8x16_t vqtbl2q_u8(const uint8x16x2_t& a,uint8x16_t b){
    for(auto& i:b)i=i<32?a[i/16][i%16]:0;return b;
}
inline uint8x8_t vadd_u8(uint8x8_t a,uint8x8_t b){for(int i=0;i<8;++i)a[i]+=b[i];return a;}
inline uint8x8_t vsub_u8(uint8x8_t a,uint8x8_t b){for(int i=0;i<8;++i)a[i]-=b[i];return a;}
inline uint8x8_t vand_u8(uint8x8_t a,uint8x8_t b){for(int i=0;i<8;++i)a[i]&=b[i];return a;}
inline uint8x8_t vcge_u8(uint8x8_t a,uint8x8_t b){for(int i=0;i<8;++i)a[i]=a[i]>=b[i]?255:0;return a;}
inline uint8x16_t vandq_u8(uint8x16_t a,uint8x16_t b){for(int i=0;i<16;++i)a[i]&=b[i];return a;}
inline uint8x16_t veorq_u8(uint8x16_t a,uint8x16_t b){for(int i=0;i<16;++i)a[i]^=b[i];return a;}
inline uint8x16_t vceqq_u8(uint8x16_t a,uint8x16_t b){for(int i=0;i<16;++i)a[i]=a[i]==b[i]?255:0;return a;}
inline uint8x8_t vshr_n_u8(uint8x8_t a,int sh){for(auto& i:a)i>>=sh;return a;}
inline uint8x16_t vshrq_n_u8(uint8x16_t a,int sh){for(auto& i:a)i>>=sh;return a;}
inline uint8_t vaddv_u8(uint8x8_t a){uint8_t r=0;for(auto i:a)r+=i;return r;}
inline uint32x2_t vdot_u32(uint32x2_t x,uint8x8_t a,uint8x8_t b){
    for(int i=0;i<8;++i)x[i/4]+=a[i]*b[i];return x;
}
inline uint32x4_t vdotq_u32(uint32x4_t x,uint8x16_t a,uint8x16_t b){
    for(int i=0;i<16;++i)x[i/4]+=a[i]*b[i];return x;
}
inline uint32x2_t vpadd_u32(uint32x2_t a,uint32x2_t b){return {a[0]+a[1],b[0]+b[1]};}
