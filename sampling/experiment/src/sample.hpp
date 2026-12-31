#pragma once
#include "solver.hpp"
#include <fstream>
#include <sstream>
#include <iomanip>
#include <functional>
namespace rb {
inline std::string cubeid(const Cube& x){
    std::string id;
    for(auto v:x.c)id+='A'+v;
    for(auto v:x.e)id+='A'+v;
    return id;
}
inline Cube parse_cube(const std::string& s){
    if(s.size()!=20)throw std::runtime_error("invalid cube");
    Cube x;
    for(int i=0;i<8;++i)x.c[i]=s[i]-'A';
    for(int i=0;i<12;++i)x.e[i]=s[i+8]-'A';
    return x;
}
inline std::string wordid(const Word& w){
    std::string id;
    for(auto v:w)id+='A'+v;
    return id;
}
inline Word parse_word(const std::string& s){
    Word x;for(char c:s)x.push_back(c-'A');return x;
}
inline int doubles(const Word& w){
    int b=0;for(int i=1;i<(int)w.size();++i)b+=w[i-1]/6==w[i]/6;
    return b;
}
inline void solutions(std::ostream& out,Solver& solver,Cube x,int lo,int hi,int prev=-1){
    for(int l=lo;l<=hi;++l){
        auto& v=solver.enumerate(x,l,prev);
        for(const auto&w:v)out<<','<<wordid(w);
    }
}
template<class Function>
void produce(const std::string& path,int n,int nt,int chunk,Function generator){
    double start=now();
    init_all(8);
    printf("Loaded, %.2fs\n",now()-start);fflush(stdout);
    std::ofstream out(path,std::ios::out|std::ios::app);
    out.exceptions(std::ios::failbit|std::ios::badbit);
    vector<Solver> solvers(nt);
    double t=now();
    for(int a=0;a<n;a+=chunk){
        int k=std::min(n-a,chunk);
        vector<std::string> data(k);
        parallel_for(k,nt,[&](int j,int th){
            std::ostringstream s;
            generator(s,solvers[th],a+j);
            data[j]=s.str();
        });
        for(const auto& line:data)out<<line<<'\n';
        out.flush();
        printf("%d/%d %.2fs, %.2f states/sec\n",a+k,n,now()-t,(a+k)/(now()-t));fflush(stdout);
    }
}
}
