#pragma once
#include "../spectrum/modes.hpp"
namespace rb::sp {
struct Wave: Mode {
    bool alternating=false;
    Wave(int id,int e,int weight,I s):Mode(std::abs(id),e,weight,s),alternating(id<0){}
    int ec()const{return edge<2?(edge?7:1):21;}
    int dim()const{return cc()*ec();}
    static array<int,2> tagged(int t){
        for(int i=0;i<6;++i)for(int j=i+1;j<7;++j)if(!t--)return {i,j};
        throw runtime_error("pair tag");
    }
    static int label(int i,int j){
        if(i>j)swap(i,j);
        assert(i>=0&&j<7&&i<j);
        return i*(13-i)/2+j-i-1;
    }
    bool neg(int j,CP p)const{
        if(!alternating)return false;
        if(k==5){
            bool odd=false;
            for(int i=0;i<6;++i)for(int l=i+1;l<6;++l)odd^=(p[i]>p[l]);
            return odd;
        }
        auto x=digits(tags.at(j));int a=-1,b=-1;
        for(int i=0;i<6;++i)if(count(x.begin(),x.end(),x[i])==2){
            if(a<0)a=i;
            else {assert(b<0);b=i;}
        }
        assert(a>=0&&b>=0);
        return p[a]>p[b];
    }
    // Pick the same representative of a charge for every permutation.
    // Valid for the extra vectors, where one color frequency is distinguished.
    CP normalized(int j)const{
        auto u=digits(tags.at(j));
        array<int,3> n{};
        for(int a:u)++n[a];
        int f=-1;
        for(int i=0;i<3;++i)if(n[i]==(k==13?0:(k==14?3:4))){assert(f==-1);f=i;}
        assert(f>=0);
        for(auto& a:u)a=(a+3-f)%3;
        return u;
    }
};
inline vector<Wave> waves(const char* path){
    ifstream f(path);
    vector<Wave> z;
    int k,e,d,n;I s;
    while(f>>k>>e>>d>>s>>n){
        Wave x(k,e,d,s);
        assert(x.dim()==n&&d>0&&d<=2000&&e>=0&&e<=3);
        x.val.resize(n);
        for(auto& v:x.val){
            f>>v.a>>v.b;
            assert(f && std::abs(v.a)<2*D && std::abs(v.b)<2*D);
        }
        z.push_back(x);
    }
    assert(f.eof()&&(z.size()==12||z.size()==15));
    return z;
}
}
