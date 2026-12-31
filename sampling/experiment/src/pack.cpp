// Compress the exact H48 balls with a one-sided dictionary. Each code describes
// 12 lower bounds (0,11,12,13), always rounded towards zero.
#define PACKLIB
#include "gen12.cpp"
namespace rb {
constexpr int D=12,FULL=(1<<D)-1;
constexpr int NB=NE/D;
static_assert(NE%D==0);
using Dict=array<array<u8,12>,256>;
Dict dict;
int dc=0;
int add(int m10,int m11,int m13){
    assert(!(m10&~m11)&&!(m11&m13)&&dc<256);
    for(int i=0;i<D;++i)dict[dc][i]=(m10>>i&1)?0:(m11>>i&1)?11:(m13>>i&1)?13:12;
    return dc++;
}
u8 no11[4096],sing11[12][4096],mult11[4096],only10[12],more10[12];
template<class F>inline void subsets(int mask,F f){
    for(int u=mask;;u=(u-1)&mask){f(u);if(!u)break;}
}
// Select exclusion masks that tend to be large but often applicable.
void greedy(int allowed13,int count,bool neg,int required,u8 *dest){
    array<double,4096> prob{};
    array<int,4096> save{};
    int dim=popcount((unsigned)allowed13);
    subsets(allowed13,[&](unsigned v){
        int k=popcount(v);
        double p=neg?.945:.60;
        prob[v]=(neg&&k>=D-1)?0:pow(p,k)*pow(1-p,dim-k);
    });
    for(int n=0;n<count;++n){
        int best=0;double score=0;
        if(n)subsets(allowed13,[&](unsigned z){
            int k=popcount(z);if(!k||k==dim)return;
            double s=0;
            subsets(allowed13^z,[&](int b){s+=prob[b|z]*max(0,k-save[b|z]);});
            if(s>score){score=s;best=z;}
        });
        int code=neg?add(0,FULL^best,0):add(0,required,best);
        subsets(allowed13^best,[&](int b){
            int k=popcount((unsigned)best);
            if(!n||save[b|best]<k){save[b|best]=k;dest[b|best]=code;}
        });
    }
}
void dictionary(){
    add(FULL,FULL,0);
    for(int j=0;j<D;++j){
        only10[j]=add(1<<j,1<<j,0);
        more10[j]=add(1<<j,FULL,0);
    }
    greedy(FULL,75,false,0,no11);
    for(int j=0;j<D;++j)greedy(FULL^(1<<j),8,false,1<<j,sing11[j]);
    greedy(FULL,60,true,0,mult11);
    assert(dc==256);
}
inline unsigned code(int m10,int m11,int high){
    if(!m11)return no11[high];
    if(m10){
        if(m10&(m10-1))return 0;
        return (m11==m10?only10:more10)[countr_zero((unsigned)m10)];
    }
    if(!(m11&(m11-1)))return sing11[countr_zero((unsigned)m11)][high];
    return mult11[FULL^m11];
}
void check_dict(){
    for(int a=0;a<4096;++a)subsets(a,[&](int b){
        subsets(FULL^a,[&](int c){
            int id=code(b,a,c);
            for(int j=0;j<D;++j){
                int bound=(b>>j&1)?0:(a>>j&1)?11:(c>>j&1)?13:12;
                assert(dict[id][j]<=bound);
            }
        });
    });
}
void write_file(const string& str,const void *p,size_t n){
    auto f=fopen(str.c_str(),"wb");
    if(!f||fwrite(p,1,n,f)!=n||fclose(f))throw runtime_error(str);
}
void fallback(int nt){
    // Min over each group of 512 orientations, capped at 10.
    // The smaller balls are generated once again to recover their minima.
    init_maps(nt);
    vector<u8> out(u64(NC)*NS*4,10);
    auto a=make_unique<Ball>();
    u64 z=key({});(*a)[z/NE].push_back(z%NE);out[z>>9]=0;
    vector<Bits> tmp(nt);
    for(int d=1;d<=9;++d){
        auto b=make_unique<Ball>();
        parallel_for(NC,nt,[&](int i,int t){
            auto ptr=&out[(u64)i*(NE>>9)];
            if(d==9){decode(read_row(d,i),[&](u32 k){if(ptr[k>>9]>d)ptr[k>>9]=d;});return;}
            bool any=false;for(auto l:links[i])any|=!(*a)[l.row].empty();
            if(!any)return;
            auto &v=tmp[t];v.fill(0);
            if(i==int(z/NE))mark(v,z%NE);
            for(auto l:links[i]){
                auto&m=*l.m;
                for(u32 k:(*a)[l.row])mark(v,int(m.sep[k>>11])*NO+m.eo[k&2047]);
            }
            auto& row=(*b)[i];
            foreach_bit(v,[&](u32 k){row.push_back(k);if(ptr[k>>9]>d)ptr[k>>9]=d;});
        });
        a=std::move(b);
    }
    write_file("work/fallback",out.data(),out.size());
}
string dest="work/table";
void pack(int nt){
    double start=now();
    filesystem::create_directories(dest);
    dictionary();check_dict();
    write_file("work/dict",&dict,sizeof(dict));
    printf("Checked dictionary at %.2fs\n",now()-start);fflush(stdout);
    fallback(nt);
    printf("Small table at %.2fs\n",now()-start);fflush(stdout);
    struct Bin{Bits d10,d11;};
    vector<Bin> tmp(nt);
    vector<array<u64,256>> counts(nt);
    atomic_int done=0;
    parallel_for(NC,nt,[&](int i,int t){
        auto &a=tmp[t].d10;auto &b=tmp[t].d11;
        a.fill(0);b.fill(0);
        decode(read_row(10,i),[&](int k){mark(a,k);});
        decode(read_row(11,i),[&](int k){mark(b,k);});
        auto r=read_row(12,i);
        vector<u8> o(NB);
        auto &hist=counts[t];
        constexpr int blocks=NE/48;
        static_assert(blocks*48==NE);
        for(int j=0;j<blocks;++j){
            u64 x=0,y=0,z=0;
            memcpy(&x,(u8*)a.data()+6*j,6);
            memcpy(&y,(u8*)b.data()+6*j,6);
            memcpy(&z,r.data()+6*j,6);
            if((x&~y)||(y&~z))throw runtime_error("non-nested balls");
            z=~z;
            for(int v=0;v<4;++v){
                int k=code(x&FULL,y&FULL,z&FULL);
                ++hist[k];o[4*j+v]=k;
                x>>=D;y>>=D;z>>=D;
            }
        }
        write_file(dest+"/"+to_string(i),o.data(),o.size());
        int k=++done;
        if(k%500==0){printf("Packed %d/%d at %.2fs\n",k,NC,now()-start);fflush(stdout);}
    });
    u64 h[14]={};
    for(auto hist:counts)for(int i=0;i<256;++i)for(int j=0;j<D;++j)h[dict[i][j]]+=hist[i];
    u64 n=0;
    for(int k:{0,11,12,13}){
        n+=h[k];printf("d <= %d: %llu, fraction %.7f\n",k,n,n/double(u64(NC)*NE));
    }
    assert(n==u64(NC)*NE);
    printf("Done %.3fs\n",now()-start);
}
}
int main(int argc,char** argv){rb::pack(argc>1?atoi(argv[1]):8);}
