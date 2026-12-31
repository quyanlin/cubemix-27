#define GENLIB
#include "gen.cpp"
namespace rb {
Buf read_row(int d,int i){
    auto name=filename(d,i);
    auto f=fopen(name.c_str(),"rb");
    if(!f)throw runtime_error(name);
    Buf b(filesystem::file_size(name));
    if(fread(b.data(),1,b.size(),f)!=b.size()||fclose(f))throw runtime_error("reading "+name);
    return b;
}
int extend(int nt){
    double start=now();
    init_maps(nt);
    auto lists=make_unique<array<Buf,NC>>();
    parallel_for(NC,nt,[&](int i,int){(*lists)[i]=read_row(11,i);});
    printf("Loaded B11, %.3fs\n",now()-start);fflush(stdout);
    vector<Bits> tmp(nt);
    atomic<u64> total=0;
    atomic_int done=0;
    u64 z=key({});
    parallel_for(NC,nt,[&](int i,int t){
        Bits &v=tmp[t];v.fill(0);
        if(i==int(z/NE))mark(v,z%NE);
        for(auto l:links[i]){
            auto &a=(*lists)[l.row];
            auto &m=*l.m;
            decode(a,[&](unsigned k){mark(v,int(m.sep[k>>11])*NO+m.eo[k&2047]);});
        }
        u64 n=0;for(auto w:v)n+=popcount(w);
        total+=n;
        auto name=filename(12,i);auto f=fopen(name.c_str(),"wb");
        if(!f||fwrite(v.data(),1,sizeof(v),f)!=sizeof(v)||fclose(f))throw runtime_error(name);
        int k=++done;
        if(k%250==0){printf("%d/%d rows, %.2fs\n",k,NC,now()-start);fflush(stdout);}
    });
    printf("B(12) = %llu, %.3fs\n",total.load(),now()-start);
    assert(total.load()==104360051690ULL);
    return 0;
}
}
#ifndef PACKLIB
int main(int argc,char** argv){return rb::extend(argc>1?atoi(argv[1]):10);}
#endif
