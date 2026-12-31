// Exact moments for the two orthogonal projections associated to R and U.
// The bipartite graph has vertices H/<R> and H/<U>, and one edge per h.
// All powers are computed by additions of nonnegative integers, base 2^64.
#include "../spectrum/groups.hpp"
#include <fstream>
#include <sstream>
using namespace rb;
using namespace rb::sp;
using Index=array<int,4>;
constexpr int m=18370800;
struct Label{
    vector<int> mul,mirror;
    vector<Index> right;
    vector<int> parity;
};
template<class P>
Label chart(P init){
    auto g=generators(2);
    auto sym=spatial.at(4);
    assert((sym.p==array<int,3>{0,1,2})&&sym.flip==4);
    constexpr bool edge=is_same_v<P,Edges>;
    auto set=[](const P& x){Cube t;if constexpr(edge)t.e=x;else t.c=x;return t;};
    auto get=[](const Cube& x){if constexpr(edge)return x.e;else return x.c;};
    vector<P> vals{init};
    map<P,int> ids;ids[init]=0;
    for(int i=0;i<int(vals.size());++i){
        for(int a:g){
            auto y=get(set(vals[i])*rb::move[a]);
            if(ids.emplace(y,int(vals.size())).second)vals.push_back(y);
        }
    }
    int n=vals.size();
    assert(n==(edge?5040:29160));
    if constexpr(edge){
        sort(vals.begin(),vals.end(),[](auto& a,auto& b){return pair{perm_par(a,15),a}<pair{perm_par(b,15),b};});
        assert(vals[0]==init);
        for(int i=0;i<n;++i)ids.at(vals[i])=i;
    }
    Label a;
    for(int i=0;i<n;++i){
        auto y=set(vals[i]);
        int p=perm_par(vals[i],edge?15:7);
        if(edge)assert(p==i/2520);
        a.parity.push_back(p);
        a.mul.push_back(ids.at(get(rb::move[0]*y)));
        a.mirror.push_back(ids.at(get(sym.transform(y))));
        a.right.push_back({ids.at(get(y*rb::move[0])),ids.at(get(y*rb::move[6])),0,0});
    }
    return a;
}
struct Side{
    struct Desc{int id,t;};
    int k;
    vector<Desc> reduce;
    vector<int> rep,orb;
    vector<Index> next;
    int count=0;
    Side(int k,const Label& c,const Label& e):k(k),reduce(29160,{-1,0}),orb(m,-1){
        for(int i=0;i<29160;++i)if(reduce[i].id<0){
            int z=i;
            for(int j=0;j<4;++j){
                assert(reduce[z].id<0);
                reduce[z]={int(rep.size()),(4-j)%4};
                z=c.right[z][k];
            }
            rep.push_back(i);
            assert(z==i);
        }
        assert(rep.size()==7290);
        for(int i=0;i<m;++i)if(orb[i]<0){
            int a=rep[i/2520],b=i%2520+c.parity[a]*2520;
            for(int t=0;t<4;++t){
                for(int r=0;r<2;++r){
                    int u=r?c.mirror[a]:a,v=r?e.mirror[b]:b;
                    int x=pack(u,v,c,e);
                    assert(orb[x]==-1||orb[x]==count);
                    orb[x]=count;
                }
                a=c.mul[a];b=e.mul[b];
            }
            assert(orb[i]==count);
            ++count;
        }
        next.resize(count,Index{-1,-1,-1,-1});
    }
    int pack(int a,int b,const Label& c,const Label& e)const{
        assert(c.parity[a]==e.parity[b]);
        auto z=reduce[a];
        for(int j=0;j<z.t;++j)b=e.right[b][k];
        assert(c.parity[rep[z.id]]==e.parity[b]);
        return z.id*2520+b%2520;
    }
    void link(const Side& other,const Label& c,const Label& e){
        for(int i=0;i<m;++i){
            int a=rep[i/2520],b=i%2520+c.parity[a]*2520;
            Index row;
            for(int j=0;j<4;++j){
                row[j]=other.orb[other.pack(a,b,c,e)];
                a=c.right[a][k];b=e.right[b][k];
            }
            sort(row.begin(),row.end());
            // This also checks equitability of the entire partition.
            auto& d=next[orb[i]];
            if(d[0]==-1)d=row;
            else assert(d==row);
        }
    }
};
// Decimal-free little-endian limbs, vertex-major. No global bignum package.
using Z=__uint128_t;
int main(int argc,char**argv){
    if(argc!=3)return 1;
    int n=atoi(argv[1]),nt=atoi(argv[2]);
    double t0=now();
    init_cube();
    auto c=chart(Cube{}.c),e=chart(Cube{}.e);
    Side r(0,c,e),u(1,c,e);r.link(u,c,e);u.link(r,c,e);
    assert(count(r.orb.begin(),r.orb.end(),0)==1);
    cerr<<"Equitable partition: "<<r.count<<" "<<u.count<<" in "<<now()-t0<<endl;
    int k=(4*n)/64+1;
    vector<u64> a(size_t(max(r.count,u.count))*k),b(a.size());
    a[0]=1;
    cout<<"0 1"<<endl;
    for(int step=1;step<=2*n;++step){
        const auto& arcs=(step%2?u:r).next;
        int d=step/32+1;
        // Each entry is bounded by 4^step. Unused high limbs are zero.
        parallel_for((arcs.size()+1023)/1024,nt,[&](int chunk,int){
            for(int i=chunk*1024;i<min(int(arcs.size()),(chunk+1)*1024);++i){
                auto q=arcs[i];
                auto x=a.data()+size_t(q[0])*k,y=a.data()+size_t(q[1])*k,z=a.data()+size_t(q[2])*k,w=a.data()+size_t(q[3])*k;
                Z carry=0;auto out=b.data()+size_t(i)*k;
                for(int j=0;j<d;++j){
                    Z h=carry+Z(x[j])+y[j]+z[j]+w[j];
                    out[j]=u64(h);
                    carry=h>>64;
                }
                assert(!carry);
            }
        });
        a.swap(b);
        if(!(step%2)){
            cout<<step/2;for(int j=0;j<d;++j)cout<<" "<<a[j];cout<<endl;
            if(step%40==0)cerr<<"moment "<<step/2<<" in "<<now()-t0<<endl;
        }
    }
}
