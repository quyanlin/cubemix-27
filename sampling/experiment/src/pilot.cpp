#include "sample.hpp"
using namespace rb;
int main(int argc,char**argv){
    if(argc<7)return 1;
    int n=atoi(argv[2]),nt=atoi(argv[3]),k=atoi(argv[4]),maxlen=atoi(argv[5]);
    u64 seed=strtoull(argv[6],nullptr,10);
    produce(argv[1],n,nt,200,[&](std::ostream& out,Solver& s,int i){
        RNG rng(seed+i);
        int step=k>=0?k:std::array<int,4>{0,27,0,26}[i%4];
        Cube x;Word w;
        if(step){
            for(int j=0;j<step;++j)w.push_back(rng(18));
            x=eval(w).inv();
        }else x=uniform_cube(rng);
        out<<i<<","<<step<<","<<cubeid(x)<<","<<wordid(w);
        for(int l=0;l<=maxlen;++l){
            double t=now();
            auto &v=s.enumerate(x,l);
            if(now()-t>1)fprintf(stderr,"slow %d %d %.2f %zu\n",i,l,now()-t,v.size());
            for(auto &sol:v)out<<","<<wordid(sol);
            if(!v.empty()&&l<=15)break;
        }
    });
}
