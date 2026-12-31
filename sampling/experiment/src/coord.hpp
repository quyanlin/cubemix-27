#pragma once
#include "cube.hpp"
namespace rb {
// H is the subgroup leaving tetrad, slice and all orientations invariant.
// H\G is partitioned into rows by a symmetry representative of the corners.
constexpr int NC=3393, NS=34650, NO=2048, NE=NS*NO, CSPACE=279936;
inline int cornerkey(const Corners& c){
    int k=0;for(int i=6;i>=0;--i) k=6*k+(c[i]>>2);return k;
}
inline int eokey(const Edges& e){
    int k=0;for(int i=10;i>=0;--i) k=2*k+(e[i]>>4);return k;
}
inline Edges eso(int k){
    Edges e{};
    for(int i=0;i<11;++i)e[i]=(k>>i&1)*16;
    e[11]=parity(k)*16;
    return e;
}
inline int ehalf(const Edges& e,int i){
    int k=0;for(int j=i+5;j>=i;--j) k=3*k+((e[j]&15)>>2);return k;
}
inline u16 sepL[729],sepR[729];
inline int sepkey(const Edges& e){return sepL[ehalf(e,0)]+sepR[ehalf(e,6)];}
inline int edgekey(const Edges& e){return (sepkey(e)<<11)+eokey(e);}
inline array<Edges,NS> esep;
inline array<Corners,NC> crep;
struct CEntry{u16 row; u8 sym,dist;};
inline CEntry ct[CSPACE];
inline void init_coords(){
    init_cube();
    std::fill_n(ct,CSPACE,CEntry{65535,0,255});
    int n=0;
    Corners c={0,1,2,3,4,5,6,7};
    for(int bits=0;bits<256;++bits)if(std::popcount((unsigned)bits)==4){
        for(int co=0;co<2187;++co){
            int t=co, o=0,p[2]={0,4};
            for(int i=0;i<8;++i){
                int w=i<7?t%3:(21-o)%3;t/=3;o+=w;
                c[i]=(p[bits>>i&1]++)+8*w;
            }
            int k=cornerkey(c);
            if(ct[k].row!=65535)continue;
            assert(n<NC);
            crep[n]=c;
            for(int s=0;s<48;++s){
                int v=cornerkey(spatial[s].transformC(c));
                if(ct[v].row==65535)ct[v]={(u16)n,(u8)isym[s],255};
                assert(ct[v].row==n);
            }
            ++n;
        }
    }
    assert(n==NC);
    vector<int> q;
    int dist[NC];std::fill_n(dist,NC,255);
    int k0=ct[cornerkey(Cube{}.c)].row;
    q.push_back(k0);dist[k0]=0;
    for(int i=0;i<(int)q.size();++i){
        Cube x;x.c=crep[q[i]];
        for(auto& m:move){
            int k=ct[cornerkey((x*m).c)].row;
            if(dist[k]==255) {dist[k]=dist[q[i]]+1;q.push_back(k);}
        }
    }
    assert((int)q.size()==NC);
    for(auto &v:ct) if(v.row<NC)v.dist=dist[v.row];
    int unroll[729][6],count[729][3]={},nr=0;
    for(int l=0;l<729;++l){
        for(int t=l,j=0;j<6;++j){
            unroll[l][j]=t%3;++count[l][t%3];t/=3;
        }
    }
    for(int l=0;l<729;++l){
        sepL[l]=nr;
        for(int r=0;r<729;++r){
            if(count[l][0]+count[r][0]!=4 || count[l][1]+count[r][1]!=4)continue;
            sepR[r]=nr-sepL[l];
            int ix[3]={0,4,8};
            for(int j=0;j<12;++j) esep[nr][j]=ix[unroll[j<6?l:r][j%6]]++;
            ++nr;
        }
    }
    assert(nr==NS);
    for(int s=0;s<NS;++s)assert(sepkey(esep[s])==s);
}
inline u64 key(const Cube& x){
    auto ce=ct[cornerkey(x.c)];
    return u64(ce.row)*NE+edgekey(spatial[ce.sym].transformE(x.e));
}
inline void check_coords(){
    RNG rand(456123);
    for(int i=0;i<30000;++i){
        Cube a=uniform_cube(rand),b=uniform_cube(rand);
        auto s=spatial[rand(48)];
        assert(s.transform(a*b)==s.transform(a)*s.transform(b));
        assert(a*a.inv()==Cube{});
        assert(a.inv()*a==Cube{});
        auto c=ct[cornerkey(a.c)];
        assert(c.row<NC && cornerkey(spatial[c.sym].transformC(a.c))==cornerkey(crep[c.row]));
        int f=rand(6);
        assert(key(move[f*3+1]*a)==key(a));
    }
}
}
