#include "bloom.hpp"
namespace rb {
static vector<int> stab[NC];
static int renamed[48][18];
void mark(Pos p,int d){
    auto c=ct[cindex(p.c)];
    Cube t=spatial[c.sym].transform(p.decode());
    auto put=[&](Cube x){
        auto k=statehash(x);
        __atomic_fetch_or(bloom[d]+bucket(k,d),flags(k),__ATOMIC_RELAXED);
    };
    put(t);
    for(auto s:stab[c.row])put(spatial[s].transform(t));
}
void grow(Pos x,int d,int prev){
    if(d>=5)mark(x,d);
    if(d==9)return;
    for(int m=0;m<18;++m)if(allowed(prev,m))grow(post[m](x),d+1,m);
}
bool smallest(const Word& w){
    for(auto& a:renamed){
        Word v;
        for(auto m:w){
            int k=a[m];
            v.push_back(k);size_t n=v.size();
            if(n>=2&&!allowed(v[n-2],k))std::swap(v[n-1],v[n-2]);
        }
        if(v<w)return false;
    }
    return true;
}
void prefix(vector<Word>& a,Word& w){
    if(w.size()==4){if(smallest(w))a.push_back(w);return;}
    for(int m=0;m<18;++m)if(w.empty()||allowed(w.back(),m)){
        w.push_back(m);prefix(a,w);w.pop_back();
    }
}
void generate(int threads){
    double t=now();
    init_fast();selfcheck_fast();
    for(int i=0;i<NC;++i)for(int s=1;s<48;++s)if(cornerkey(spatial[s].transformC(crep[i]))==cornerkey(crep[i]))stab[i].push_back(s);
    for(int j=0;j<48;++j)for(int m=0;m<18;++m){
        Cube v=spatial[j].transform(move[m]);
        renamed[j][m]=std::find(move.begin(),move.end(),v)-move.begin();
        assert(renamed[j][m]<18);
    }
    for(int d=5;d<=9;++d)bloom[d]=(u64*)calloc(1ULL<<logw[d],8);
    vector<Word> seeds;Word tmp;
    prefix(seeds,tmp);printf("%zu prefix orbits\n",seeds.size());fflush(stdout);
    parallel_for(seeds.size(),threads,[&](int i,int){
        auto &w=seeds[i];grow(Pos::encode(eval(w)),4,w.back());
    });
    for(int d=5;d<=9;++d){
        u64 n=1ULL<<logw[d],b=0;
        for(u64 j=0;j<n;++j)b+=std::popcount(bloom[d][j]);
        printf("%d %.4f %.2fs\n",d,double(b)/(64*n),now()-t);fflush(stdout);
        auto f=fopen(("work/filter"+std::to_string(d)).c_str(),"wb");
        if(!f||fwrite(bloom[d],8,n,f)!=n||fclose(f))throw std::runtime_error("filter");
        free(bloom[d]);
    }
    read_bloom();
}
}
int main(){rb::generate(8);}
