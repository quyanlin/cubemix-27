#include "sample.hpp"
using namespace rb;
// Input rows contain a uniform state (inverse target) and independent prefixes.
// A colon separates each prefix from the recorded solutions. No solution counts
// without explicit witnesses are ever needed for the statistical upper bound.
int main(int argc,char**argv){
    if(argc<6)return 1;
    int nt=atoi(argv[3]),k=atoi(argv[4]),bs=atoi(argv[5]);
    std::ifstream f(argv[1]);
    if(!f)throw std::runtime_error("input");
    std::string row;vector<std::string> data;
    while(std::getline(f,row))data.push_back(row);
    int off=argc>6?atoi(argv[6]):0;
    int lim=argc>7?atoi(argv[7]):(int)data.size();
    if(off<0||lim>(int)data.size()||lim<=off)return 2;
    std::atomic<int> cuts=0;
    produce(argv[2],lim-off,nt,bs,[&](std::ostream& out,Solver& s,int i){
        std::istringstream in(data[i+off]);
        std::string id,t;
        in>>id;Cube x=parse_cube(id);
        out<<id;
        bool saturated=false;
        for(int d=0;d<=k;++d){
            auto &v=s.enumerate(x,d);
            if(s.cutoff)++cuts;
            for(auto &w:v)out<<","<<wordid(w);
            if(!v.empty()&&d<=15){saturated=true;break;}
        }
        if(saturated)return;
        while(in>>t){
            Word p=parse_word(t);
            if(!normal(p)||p.empty())throw std::runtime_error("prefix");
            Cube y=eval(p,x);
            auto& v=s.enumerate(y,k,p.back());
            if(s.cutoff)++cuts;
            out<<":"<<t;
            for(auto& w:v)out<<","<<wordid(w);
        }
    });
    printf("Cutoffs %d\n",cuts.load());
}
