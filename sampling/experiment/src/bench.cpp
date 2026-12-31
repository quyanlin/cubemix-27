#include "solver.hpp"
using namespace rb;
int main(int argc,char** argv){
    int n=argc>1?atoi(argv[1]):18, nt=argc>2?atoi(argv[2]):10, N=argc>3?atoi(argv[3]):nt*10;
    double t0=now();
    init_all(8);printf("Init %.3fs\n",now()-t0);fflush(stdout);
    RNG r(8127);
    auto a=std::make_unique<Solver>();
    for(int i=0;i<150;++i){
        int len=1+r(14);
        Word w;int prev=-1;
        for(int j=0;j<len;++j){int m;do m=r(18);while(!allowed(prev,m));w.push_back(m);prev=m;}
        auto x=eval(w).inv();
        auto& s=a->enumerate(x,len);
        if(!std::binary_search(s.begin(),s.end(),w)){
            printf("FAIL %s\n",notation(w).c_str());return 1;
        }
    }
    printf("Short checks passed %.3fs\n",now()-t0);fflush(stdout);
    std::vector<Solver> v(nt);
    std::atomic<u64> count=0;
    std::vector<Cube> inputs(N);
    for(auto &c:inputs)c=uniform_cube(r);
    double t=now();
    parallel_for(N,nt,[&](int i,int j){
        auto x=v[j].nodes[9],y=v[j].nodes[4],z1=v[j].nodes[10],z2=v[j].nodes[11];
        auto &z=v[j].enumerate(inputs[i],n);
        if(i<15||v[j].nodes[9]-x>5000)printf("%d %lu %llu %llu %llu %llu\n",i,z.size(),v[j].nodes[11]-z2,v[j].nodes[10]-z1,v[j].nodes[9]-x,v[j].nodes[4]-y);
        count+=z.size();
    });
    double s=now()-t;
    printf("n=%d nt=%d N=%d total=%llu avg=%.5f %.4fs, %.3f cubes/s, %.4fs CPU/cube\n",n,nt,N,count.load(),double(count)/N,s,N/s,s*nt/N);
    double all=0;
    for(int k=13;k>=TAIL;--k){
        double h=0,q=0,p=0;
        for(auto& u:v){h+=u.nodes[k];q+=u.pq[k];p+=u.pf[k];}
        printf("r=%d nodes=%10.2f q=%10.2f p=%10.2f\n",k,h/N,q/N,p/N);all+=p+q;
    }
    printf("all %.4f M probes/cube, %.2f M/s\n",all/N*1e-6,all*1e-6/s);
}
