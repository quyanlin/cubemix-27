#pragma once
#include "groups.hpp"
#include <fstream>
#include <iomanip>
namespace rb::sp {
using I=int64_t;
using Int=__int128_t;
using Z=__uint128_t;
inline string show(Z n){return n<10?to_string(int(n)):show(n/10)+char(48+n%10);}
inline I rnd(Int a,Int b){
    Int x=(a>=0?(a+b/2)/b:-((-a+b/2)/b));
    assert(INT64_MIN<x&&x<=INT64_MAX);
    return I(x);
}
template<class T>struct Eisen{
    T a=0,b=0;
    Eisen operator+(Eisen t) const{return {a+t.a,b+t.b};}
    Eisen operator-(Eisen t) const{return {a-t.a,b-t.b};}
    Eisen operator*(T s) const{return {a*s,b*s};}
    Eisen conj()const{return {a-b,-b};}
    Eisen rot(int p) const{return p==1?Eisen{-b,a-b}:p==2?Eisen{b-a,-a}:*this;}
    Eisen<Int> dot(Eisen t)const{ // conjugate of this times t
        return {Int(a-b)*t.a+Int(b)*t.b,Int(a)*t.b-Int(b)*t.a};
    }
    Z norm()const{return Z(a)*a+Z(b)*b-Z(a)*b;}
};
using Xi=Eisen<I>;
using EB=Eisen<Int>;
constexpr I D=I(1)<<50;
using CP=array<int,6>;
using EP=array<int,7>;
struct Active {
    CP cs;
    EP es;
    Active(){
        int a=0,b=0;
        for(int i=0;i<8;++i)if(move[0].c[i]!=i||move[6].c[i]!=i)cs.at(a++)=i;
        for(int i=0;i<12;++i)if(move[0].e[i]!=i||move[6].e[i]!=i)es.at(b++)=i;
        assert(a==6&&b==7);
    }
    CP cperm(const Corners& c)const{
        CP t{};
        for(int i=0;i<6;++i){
            int j=find(cs.begin(),cs.end(),c[cs[i]]&7)-cs.begin();
            t.at(j)=i;
        }
        return t;
    }
    CP twist(const Corners& c)const{
        CP t{};
        for(int i=0;i<6;++i){
            int j=find(cs.begin(),cs.end(),c[cs[i]]&7)-cs.begin();
            t.at(j)=c[cs[i]]/8;
        }
        return t;
    }
    EP eperm(const Edges& e)const{
        EP t{};
        for(int i=0;i<7;++i){
            int j=find(es.begin(),es.end(),e[es[i]]&15)-es.begin();
            t.at(j)=i;
        }
        return t;
    }
};
inline CP digits(int x){
    CP t{};
    for(auto &a:t){a=x%3;x/=3;}
    return t;
}
inline int code(CP t){
    int v=0;for(int i=4;i>=0;--i)v=3*v+(t[i]+3-t[5])%3;
    return v;
}
struct Mode{
    int k,edge,coef;
    I freq;
    vector<Xi> val;
    vector<int> tags;
    int ec()const{return edge?7:1;}
    int cc()const{return int(tags.size());}
    int dim()const{return cc()*ec();}
    int action(int q,CP p)const{
        if(!k)return p.at(q);
        auto x=digits(q);CP out;
        for(int j=0;j<6;++j)out.at(p[j])=x[j];
        return code(out);
    }
    int act(int j,CP p)const{
        int q=action(tags.at(j),p);
        int i=find(tags.begin(),tags.end(),q)-tags.begin();assert(i<cc());
        return i;
    }
    int phase(int j,CP t)const{
        if(!k)return 0;
        auto v=digits(tags.at(j));return inner_product(v.begin(),v.end(),t.begin(),0)%3;
    }
    Mode()=default;
    Mode(int k,int e,int d,I f):k(k),edge(e),coef(d),freq(f){
        if(!k)tags={0,1,2,3,4,5};
        else{
            Active A;
            tags={k};
            for(int j=0;j<cc();++j)for(int m:generators(2)){
                int q=action(tags[j],A.cperm(move[m].c));
                if(find(tags.begin(),tags.end(),q)==tags.end())tags.push_back(q);
            }
            sort(tags.begin(),tags.end());
        }
    }
};
inline vector<Mode> read_modes(const char*path){
    ifstream in(path);
    vector<Mode> out;
    int k,e,d,n;I f;
    while(in>>k>>e>>d>>f>>n){
        Mode z(k,e,d,f);
        assert(z.dim()==n&&d>0&&d<=1000);
        z.val.resize(n);
        for(auto &x:z.val){
            in>>x.a>>x.b;
            assert(in && std::abs(x.a)<=2*D && std::abs(x.b)<=2*D);
        }
        out.push_back(z);
    }
    assert(in.eof()&&out.size()>=6);
    return out;
}
} // namespace
