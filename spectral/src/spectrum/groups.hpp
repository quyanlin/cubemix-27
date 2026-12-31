#pragma once
#include "../cube.hpp"
#include <map>
#include <numeric>
#include <iostream>
#include <cmath>
namespace rb::sp {
using namespace std;
using Row = array<int,18>;
struct Factor {
    vector<Row> op;
    vector<int> parity;
    int n()const{return int(op.size());}
};
inline vector<int> generators(int which){
    vector<int> v;
    for(int f=0;f<6;++f){
        if(which==2&&f!=0&&f!=2)continue;
        if(which==3&&f>=3)continue;
        if(which==4&&f>=4)continue;
        for(int m=0;m<3;++m)v.push_back(3*f+m);
    }
    return v;
}
template<class T,class F>
Factor orbit(T start,int which,F action){
    Factor x;
    map<T,int> ids;
    ids.emplace(start,0);
    vector<T> z{start};
    auto gens=generators(which);
    for(int i=0;i<(int)z.size();++i){
        Row a{};
        for(int m:gens){
            T w=action(z[i],m);
            auto [it,ins]=ids.emplace(w,int(z.size()));
            if(ins)z.push_back(w);
            a[m]=it->second;
        }
        x.op.push_back(a);
    }
    for(int m:gens)for(int i=0;i<x.n();++i)assert(x.op[x.op[i][m]][im(m)]==i);
    return x;
}
inline int perm_par(const auto& p,int mask){
    int n=0;
    for(int i=0;i<int(p.size());++i)for(int j=0;j<i;++j)n^=(p[i]&mask)<(p[j]&mask);
    return n;
}
// Enumerate the corner and edge projections of <R,U>, separately. The
// product walk is indexed by the matching-parity part of these projections.
inline Factor corner2(){
    auto c=orbit(Cube{}.c,2,[](Corners a,int m){Cube x;x.c=a;return (x*move[m]).c;});
    assert(c.n()==29160);
    c.parity.resize(c.n(),-1);c.parity[0]=0;
    auto gen=generators(2);
    for(int i=0;i<c.n();++i){
        assert(c.parity[i]>=0);
        for(int m:gen){
            auto& v=c.parity[c.op[i][m]];
            assert(v==-1||v==(c.parity[i]^(m%3!=1)));
            v=c.parity[i]^(m%3!=1);
        }
    }
    return c;
}
inline Factor edge2(){
    auto e=orbit(Cube{}.e,2,[](Edges a,int m){Cube x;x.e=a;return (x*move[m]).e;});
    assert(e.n()==5040);
    vector<int> p(e.n(),-1),id(e.n());
    p[0]=0;
    auto gen=generators(2);
    int cnt[2]={};
    for(int j=0;j<e.n();++j){
        assert(p[j]>=0);
        id[j]=(cnt[p[j]]++)+2520*p[j];
        for(int m:gen)p[e.op[j][m]]=p[j]^(m%3!=1);
    }
    assert(cnt[0]==2520&&cnt[1]==2520);
    Factor t;
    t.op.resize(e.n());
    for(int j=0;j<e.n();++j) for(int m:gen)t.op[id[j]][m]=id[e.op[j][m]];
    return t;
}
inline Factor corner_quotient(int which){
    auto gen=generators(2);
    vector<Corners> perm{Cube{}.c};
    bool active[8]={};
    for(int m:gen)for(int j=0;j<8;++j)if(move[m].c[j]!=j)active[j]=true;
    for(int i=0;i<int(perm.size());++i)for(int m:gen){
        Cube x;x.c=perm[i];
        auto p=(x*move[m]).c;
        for(auto &v:p)v&=7;
        if(find(perm.begin(),perm.end(),p)==perm.end())perm.push_back(p);
    }
    assert(perm.size()==120);
    // The size 120*3^5 implies all zero-sum twists on the six moved slots.
    auto canon=[&](const Corners& a){
        Corners z=a;
        for(int i=0;i<8;++i)if(active[z[i]&7])z[i]&=7;
        for(auto &p:perm){
            Corners y;
            for(int i=0;i<8;++i)y[i]=active[a[i]&7]?p[a[i]&7]:a[i];
            if(y<z)z=y;
        }
        return z;
    };
    auto q=orbit(canon(Cube{}.c),which,[&](Corners a,int m){
        Cube x;x.c=a;return canon((x*move[m]).c);
    });
    assert(q.n()==3024);
    return q;
}
inline Factor edge_quotient(int which,int sub=2){
    // Ordered locations of the pieces outside the moving set of the subgroup.
    Edges y{};
    for(int m:generators(sub))for(int i=0;i<12;++i)if((move[m].e[i]&15)!=i)y[i]=1;
    int cnt=0;
    for(auto &u:y){bool a=u;u=a?0:++cnt;}
    auto q=orbit(y,which,[](Edges e,int m){
        Edges d;for(int i=0;i<12;++i)d[i]=e[move[m].e[i]&15];return d;
    });
    assert(q.n()==(which==3?720:sub==3?132:95040));
    return q;
}
inline Factor edge_bits(){
    auto q=orbit(0,6,[](int e,int m){
        int f=0;
        for(int i=0;i<12;++i){
            int a=move[m].e[i],j=a&15;
            int b=(e>>j&1)^(a>>4)^(i>=8)^(j>=8);f|=b<<i;
        }
        return f;
    });
    assert(q.n()==2048);
    return q;
}
inline Factor trivial(){Factor a;a.op.resize(1);return a;}
}
