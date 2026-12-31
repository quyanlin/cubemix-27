// Exact BFS in the H48 quotient, by rows, up to depth 11.
// Each row of a ball is stored as a sorted list of delta-coded edge indices.
#include "coord.hpp"
#include <filesystem>
#include <memory>
namespace rb {
using namespace std;
struct EdgeMap{u16 sep[NS],eo[NO];};
struct Link{int row;EdgeMap* m;};
static EdgeMap maps[48][18];
static Link links[NC][18];
void init_maps(int threads){
    init_coords();
    check_coords();
    for(int i=0;i<NC;++i)for(int m=0;m<18;++m){
        Cube x;x.c=crep[i];
        auto v=ct[cornerkey((x*move[m]).c)];
        links[i][m]={(int)v.row,&maps[isym[v.sym]][im(m)]};
    }
    parallel_for(48,threads,[](int s,int){
        for(int m=0;m<18;++m){
            auto& a=maps[s][m];
            auto inv=[&](const Edges& e){Cube z;z.e=spatial[s].transformE(e);return (z*move[m]).e;};
            for(int j=0;j<NS;++j)a.sep[j]=sepkey(inv(esep[j]));
            for(int j=0;j<NO;++j)a.eo[j]=eokey(inv(eso(j)));
        }
    });
    RNG r(3472);
    for(int k=0;k<10000;++k){
        int i=r(NC),m=r(18),e=r(NE);
        Cube x;x.c=crep[i];x.e=esep[e/NO];
        for(int j=0;j<12;++j)x.e[j]+=eso(e%NO)[j];
        u64 y=key(x*move[m]);auto t=links[i][m];
        assert(y/NE==t.row && t.m->sep[y%NE/NO]*NO+t.m->eo[y%NO]==e);
    }
}
constexpr int NW=NE/64;
using Bits=array<u64,NW>;
using List=vector<u32>;
using Ball=array<List,NC>;
using Buf=vector<u8>;
inline void mark(Bits& b,int e){b[e>>6]|=1ULL<<(e&63);}
template<class F> inline void foreach_bit(const Bits& b,F f){
    for(unsigned i=0;i<NW;++i)for(u64 x=b[i];x;x&=x-1)f(i*64+std::countr_zero(x));
}
template<class F> inline void decode(const Buf& v,F f){
    int j=-1;
    for(unsigned i=0;i<v.size();){
        unsigned v0=v[i++];
        if(v0==0){unsigned t;memcpy(&t,&v[i],4);i+=4;j=t;}
        else j+=v0;
        f(j);
    }
}
inline void encode(Buf& b,int &last,int v){
    if(v-last<256)b.push_back(v-last);
    else {b.push_back(0);for(int j=0;j<4;++j)b.push_back(v>>(8*j));}
    last=v;
}
string dirname="work/bfs";
string filename(int d,int i){return dirname+"/"+to_string(d)+"-"+to_string(i)+".dat";}
void dump(int d,int i,Buf& b){
    auto name=filename(d,i);
    auto f=fopen(name.c_str(),"wb");
    if(!f || fwrite(b.data(),1,b.size(),f)!=b.size() || fclose(f)!=0)throw runtime_error("writing "+name);
}
void save_shell(const Ball& x,int d,int nt){
    parallel_for(NC,nt,[&](int i,int){
        Buf v;int last=-1;v.reserve(x[i].size());
        for(auto y:x[i])encode(v,last,y);
        dump(d,i,v);
    });
}
const u64 check[12]={0,0,0,0,0,0,0,0,0,0,1150763320ULL,13196610669ULL};
int bfs(int nt){
    double start=now();
    filesystem::create_directories(dirname);
    init_maps(nt);
    u64 z=key({});
    auto a=make_unique<Ball>();
    (*a)[z/NE].push_back(z%NE);
    for(int d=1;d<=11;++d){
        bool disk=d==11;
        auto b=make_unique<Ball>();
        vector<Bits> tmp(nt);
        atomic<u64> total=0;
        auto rows=vector<int>(NC);
        for(int j=0;j<NC;++j)rows[j]=j;
        auto work=[&](int i){u64 n=0;for(auto l:links[i])n+=(*a)[l.row].size();return n;};
        sort(rows.begin(),rows.end(),[&](int i,int j){return work(i)>work(j);});
        parallel_for(NC,nt,[&](int r,int t){
            int i=rows[r];
            if(!work(i)&&i!=int(z/NE))return;
            auto &v=tmp[t];
            v.fill(0);
            if(i==int(z/NE))mark(v,z%NE);
            for(auto l:links[i]){
                auto& prev=(*a)[l.row];
                auto& m=*l.m;
                for(u32 k:prev) mark(v,(int)m.sep[k>>11]*NO+m.eo[k&2047]);
            }
            if(disk){
                Buf out;out.reserve(5*1024*1024);
                int last=-1, cnt=0;
                foreach_bit(v,[&](u32 k){encode(out,last,k);++cnt;});
                dump(d,i,out);total+=cnt;
            }else{
                auto& out=(*b)[i];
                int cnt=0;
                for(u64 x:v)cnt+=popcount(x);
                out.reserve(cnt);
                foreach_bit(v,[&](u32 k){out.push_back(k);});
                total+=cnt;
            }
        });
        a=std::move(b);
        printf("B(%d) = %llu, %.3fs\n",d,total.load(),now()-start);fflush(stdout);
        if(check[d]&&check[d]!=total.load())fprintf(stderr,"Check : %llu != %llu\n",check[d],total.load());
        if(d==10||d==9)save_shell(*a,d,nt);
    }
    return 0;
}
}
#ifndef GENLIB
int main(int argc,char** argv){return rb::bfs(argc>1?atoi(argv[1]):10);}
#endif
