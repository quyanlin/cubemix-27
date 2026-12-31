#pragma once
#include "bloom.hpp"
#include <unordered_map>
namespace rb {
// Want normal words w of exactly 'length' moves with input * w = identity.
// We may extend from either end. If A and B are the letters already chosen,
// u = B^(-1) * input * A, and v=u^(-1). Each completion is A M B^(-1).
// Left half turns preserve H\\G. Opposite quarter turns of one face have
// the same left action on the H-coset, so their inverse test is shared.
struct Side {
    V e;V8 c;u64 w;
    Pos pos() const{return {e,c};}
    Side extend(Pos p,int m) const{return {p.e,p.c,(w<<5)+m+1};}
    int last() const{return (w&31)-1;}
};
inline Word word(u64 k){
    Word w;
    while(k){w.push_back((k&31)-1);k>>=5;}
    std::reverse(w.begin(),w.end());
    return w;
}
struct Frame {Side s[2];int d[2];};
struct Schedule {
    int first=0,n=0;
    int count()const{return n;}
};
constexpr unsigned faceset(int last,int side){
    if(last<0)return 63;
    int f=last/3;
    return 63^((1<<f)|(((f&1)==side)?0:(1<<(f^1))));
}
struct KeyHash {
    size_t operator()(const Cube& a)const{
        u64 x=0,y=0;u32 z=0;
        memcpy(&x,a.c.data(),8);memcpy(&y,a.e.data(),8);memcpy(&z,a.e.data()+8,4);
        return std::rotl(x*0x9e3779b97f4a7c15ULL,19)^(y*0x42f0e1eba9ea3693ULL)^(u64(z)*0xd33ad6529425a39bULL);
    }
};
constexpr int TAIL=4;
inline std::unordered_multimap<Cube,u64,KeyHash> tail;
inline void init_tail(int d=0,u64 w=0,Cube x={}){
    if(d==TAIL){tail.emplace(x.inv(),w);return;}
    for(int m=0;m<18;++m)if(allowed(int(w&31)-1,m))init_tail(d+1,(w<<5)+m+1,x*move[m]);
}
inline void init_all(int nt){
    load(nt);check_bounds();init_tail();read_bloom();
}
constexpr int BS=32;
struct Batch{
    struct Trial{u64 k;u32 i;u16 m,dir;};
    struct Trial2{u64 k;u32 i;u8 m,dir,h;};
    Frame a[BS];
    Trial inv[7*BS];
    Trial2 fwd[18*BS];
    int n=0;
};
struct Solver {
    Batch buf[4];
    Cube root;
    int target;
    int before=-1;
    vector<Word> sol;
    struct Capped {};
    size_t solmax=1000000;
    u64 slowmax=20000000, steps=0;bool cutoff=false;
    u64 nodes[25]={},pq[25]={},pf[25]={};
    static inline Frame start(Cube x){
        auto a=Pos::encode(x),b=Pos::encode(x.inv());
        return {{{a.e,a.c,0},{b.e,b.c,0}},{0,0}};
    }
    void record(const Frame& f,u64 suffix,int extra=0){
        Word a=word(f.s[0].w),b=word(f.s[1].w),z=word(suffix);
        (void)extra;
        a.insert(a.end(),z.begin(),z.end());
        for(auto j=b.rbegin();j!=b.rend();++j)a.push_back(im(*j));
        if(!normal(a)||(!a.empty()&&!allowed(before,a[0])))return;
        if((int)a.size()!=target||eval(a,root)!=Cube{})throw std::runtime_error("failed replay");
        sol.push_back(a);
        if(sol.size()>=solmax)throw Capped{};
    }
    void slow_orig(const Frame& f,int r,u64 more=0){
        if(++steps>slowmax)throw Capped{};
        ++nodes[r];
        auto a=f.s[0].pos(),b=f.s[1].pos();
        if(r==TAIL){
            auto it=tail.equal_range(a.decode());
            for(auto j=it.first;j!=it.second;++j)record(f,(more<<(5*TAIL))|j->second);
            return;
        }
        if(r==0){if(a.decode()==Cube{})record(f,more);return;}
        int last=more?int(more&31)-1:f.s[0].last();
        if(last<0)last=before;
        unsigned mask=faceset(last,0);
        int hb=f.d[1];
        for(;mask;mask&=mask-1){
            int m=std::countr_zero(mask)*3;
            int v=bound(findkey(pre[m](b)));
            for(int k=0;k<3;++k){
                int h=k==1?hb:v;
                if(h>r-1)continue;
                Pos x=post[m+k](a);
                int u=bound(findkey(x));
                if(u>r-1)continue;
                Pos y=pre[m+k](b);
                Frame g={{{x.e,x.c,f.s[0].w},{y.e,y.c,f.s[1].w}},{u,h}};
                slow_orig(g,r-1,(more<<5)+m+k+1);
            }
        }
    }
    void finish(const Frame& f,Pos a,int r,u64 more=0){
        if(++steps>slowmax)throw Capped{};
        ++nodes[r];
        if(r==TAIL){
            auto it=tail.equal_range(a.decode());
            for(auto j=it.first;j!=it.second;++j)record(f,(more<<(5*TAIL))|j->second);
            return;
        }
        if(!maybe(a,r))return;
        int last=more?int(more&31)-1:f.s[0].last();
        if(last<0)last=before;
        for(unsigned mask=faceset(last,0);mask;mask&=mask-1){
            int m=std::countr_zero(mask)*3;
            for(int k=0;k<3;++k)finish(f,post[m+k](a),r-1,(more<<5)+m+k+1);
        }
    }
    void slow(const Frame& f,int r){
        if(r<TAIL)slow_orig(f,r);
        else finish(f,f.s[0].pos(),r);
    }
    template<int R> inline void push(const Frame& a){
        if constexpr(R<=9){
            slow(a,R);
        }else{
            Batch& b=buf[R-10];
            b.a[b.n++]=a;
            if(b.n==BS) flush<R>();
        }
    }
    template<int R> __attribute__((noinline)) void flush(){
        Batch& b=buf[R-10];int cnt=b.n;
        b.n=0;
        nodes[R]+=cnt;
        int nq=0,nf=0;
        for(int i=0;i<cnt;++i){
            auto &f=b.a[i];
            int last=f.s[0].last();
            if(last<0)last=before;
            unsigned direct=faceset(last,0),rev=faceset(f.s[1].last(),1);
            int dir=0;
            if constexpr(R!=13){
                int nd=std::popcount(direct)*(3-(f.d[1]==R));
                int ni=std::popcount(rev)*(3-(f.d[0]==R));
                dir=nd>ni;
            }
            Pos other=f.s[1-dir].pos();
            unsigned mask=dir?rev:direct;
            if constexpr(R==13)b.inv[nq++]={probe(other),(u32)i,(u16)(32+mask),0};
            else if(f.d[1-dir]<R){
                auto p=f.s[dir].pos();
                for(unsigned bits=mask;bits;bits&=bits-1){
                    int m=3*std::countr_zero(bits)+1;
                    b.fwd[nf++]={probe(post[m](p)),(u32)i,(u8)m,(u8)dir,(u8)f.d[1-dir]};
                }
            }
            for(unsigned bits=mask;bits;bits&=bits-1){
                int m=3*std::countr_zero(bits);
                b.inv[nq++]={probe(pre[m](other)),(u32)i,(u16)m,(u16)dir};
            }
        }
        for(int j=0;j<nq;++j){
            auto z=b.inv[j];
            int v=rawbound(z.k);
            if(v>=R)continue;
            auto p=b.a[z.i].s[z.dir].pos();
            if constexpr(R==13)if(z.m>=32){
                for(unsigned bits=z.m-32;bits;bits&=bits-1){
                    int m=3*std::countr_zero(bits)+1;
                    b.fwd[nf++]={probe(post[m](p)),z.i,(u8)m,0,(u8)v};
                }
                continue;
            }
            b.fwd[nf++]={probe(post[z.m](p)),z.i,(u8)z.m,(u8)z.dir,(u8)v};
            b.fwd[nf++]={probe(post[z.m+2](p)),z.i,(u8)(z.m+2),(u8)z.dir,(u8)v};
        }
        pq[R]+=nq;pf[R]+=nf;
        for(int j=0;j<nf;++j){
            auto z=b.fwd[j];
            int u=rawbound(z.k);
            if(u>=R)continue;
            const Frame &f=b.a[z.i];
            int d=z.dir;
            auto &a=f.s[d],&v=f.s[1-d];
            Pos y=pre[z.m](v.pos());
            Frame g;
            if constexpr(R==10){
                if(!maybe(post[z.m](a.pos()),9))continue;
            }
            g.s[d]=a.extend(post[z.m](a.pos()),z.m);
            g.s[1-d]={y.e,y.c,v.w};
            g.d[d]=u;g.d[1-d]=z.h;
            push<R-1>(g);
        }
    }
    void prefix(const Frame& f,int r){
        if(r==13){push<13>(f);return;}
        int prev=f.s[0].last();if(prev<0)prev=before;
        for(int m=0;m<18;++m)if(allowed(prev,m)){
            Pos y=pre[m](f.s[1].pos());
            Frame g={{f.s[0].extend(post[m](f.s[0].pos()),m),{y.e,y.c,0}},{0,0}};
            prefix(g,r-1);
        }
    }
    const vector<Word>& enumerate(Cube x,int n,int preceding=-1){
        assert(n>=0&&n<=20);
        root=x;target=n;before=preceding;sol.clear();
        cutoff=false;steps=0;
        try{
        auto f=start(x);
        if(n>=13)prefix(f,n);
        else{
            f.d[0]=bound(findkey(f.s[0].pos()));f.d[1]=bound(findkey(f.s[1].pos()));
            if(f.d[0]<=n&&f.d[1]<=n){
                if(n==12)push<12>(f);
                else if(n==11)push<11>(f);
                else if(n==10)push<10>(f);
                else slow(f,n);
            }
        }
        if(buf[3].n)flush<13>();
        if(buf[2].n)flush<12>();
        if(buf[1].n)flush<11>();
        if(buf[0].n)flush<10>();
        }catch(const Capped&){cutoff=true;for(auto& b:buf)b.n=0;}
        std::sort(sol.begin(),sol.end());
        if(std::adjacent_find(sol.begin(),sol.end())!=sol.end())throw std::runtime_error("duplicate");
        return sol;
    }
};
}
