#include "sample.hpp"
using namespace rb;
// The root solver receives only the 20 cubie codes, with labels withheld.
// Results are deterministic, including work limits, and replayed on output.
void roots(std::ostream& out,Solver& s,const std::string &id){
    if(id.size()!=20)throw std::runtime_error("invalid state length");
    Cube x=parse_cube(id);
    out<<id;
    s.solmax=32;
    for(int d=0;d<=18;++d){
        auto &v=s.enumerate(x,d);
        bool enough=false;
        for(auto &w:v){
            out<<","<<wordid(w);
            if(d<=15||(d==16&&doubles(w)>=3))enough=true;
        }
        if(enough||v.size()>=32||(d==16&&v.size()>=6))break;
    }
}
void extensions(std::ostream& out,Solver& s,const std::string &line){
    std::istringstream in(line);std::string id,t;in>>id;
    Cube x=parse_cube(id);out<<id;
    s.solmax=96;
    while(in>>t){
        Word p=parse_word(t);
        if(!normal(p)||p.empty())throw std::runtime_error("prefix");
        Cube y=eval(p,x);
        out<<":"<<t;
        auto& v=s.enumerate(y,18,p.back());
        for(auto& w:v)out<<","<<wordid(w);
    }
}
int main(int argc,char**argv){
    if(argc<6){fprintf(stderr,"confirm roots|extend INPUT OUTPUT THREADS CHUNK [begin [end]]\n");return 1;}
    std::string mode=argv[1];
    if(mode!="roots"&&mode!="extend")return 1;
    int nt=atoi(argv[4]),chunk=atoi(argv[5]);
    std::ifstream f(argv[2]);if(!f)throw std::runtime_error("input");
    std::string row;vector<std::string> data;
    while(std::getline(f,row))data.push_back(row);
    int off=argc>6?atoi(argv[6]):0;
    int lim=argc>7?atoi(argv[7]):(int)data.size();
    if(off<0||lim>(int)data.size()||lim<=off)return 2;
    produce(argv[3],lim-off,nt,chunk,[&](std::ostream& out,Solver& s,int i){
        if(mode=="roots")roots(out,s,data[i+off]);
        else extensions(out,s,data[i+off]);
    });
}
