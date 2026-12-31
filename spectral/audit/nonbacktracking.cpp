// Independent two-generator check. Inputs are three 48-sticker permutations.
// The state is a pair of 24-sticker actions of equal parity. Build both
// quotient maps directly on this product and check every neighbour multiset.
// Non-backtracking counts use the GMP limb routines. No archive headers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdlib>
#include <cstdint>
#include <iostream>
#include <map>
#include <numeric>
#include <thread>
#include <vector>
#include <gmp.h>
using namespace std;
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
static_assert(GMP_NUMB_BITS == 64);
using P = array<int,24>;
using Row = array<int,4>;
using Pair = array<int,2>;
constexpr int HALF=2520;
constexpr int H=29160*HALF;
P mul(const P& a,const P& b) {
    P t;
    for(int j=0;j<24;j++) t[j]=a.at(b[j]);
    return t;
}
int parity(const P& g,int w) {
    int p=0;
    for(int i=0;i<24;i+=w){
        for(int j=0;j<i;j+=w) p ^= (g[i]>g[j]);
        for(int j=1;j<w;j++) assert(g[i]/w==g[i+j]/w);
    }
    return p;
}
struct Index {
    vector<Row> to;
    vector<int> sign;
    Index(P r,P u,P mirror,int width) {
        P id;
        iota(id.begin(),id.end(),0);
        assert(mul(mirror,mirror)==id);
        map<P,int> ids;
        vector<P> all;
        auto insert = [&](const P& x) {
            auto entry=ids.emplace(x,int(all.size()));
            if (entry.second) all.push_back(x);
        };
        insert(id);
        for(size_t j=0;j<all.size();++j) {
            const auto a=all[j];
            insert(mul(r,a));
            insert(mul(u,a));
        }
        assert(int(all.size())==(width==3?29160:5040));
        if(width==2) {
            stable_partition(all.begin(),all.end(),[&](const P& g){return !parity(g,2);});
            for(int j=0;j<(int)all.size();j++) ids.at(all[j])=j;
        }
        assert(all.front()==id);
        for(const auto& a:all){
            if(width==2) assert(parity(a,2)==(int)to.size()/HALF);
            sign.push_back(parity(a,width));
            to.push_back({ids.at(mul(a,r)),ids.at(mul(a,u)),ids.at(mul(r,a)),
                          ids.at(mul(mirror,mul(a,mirror)))});
        }
    }
};
struct Product {
    const Index &corner,&edge;
    int move(int x,int k) const {
        int c=x/HALF,e=x%HALF+HALF*corner.sign[c];
        int a=corner.to[c][k],b=edge.to[e][k];
        assert(corner.sign[a]==b/HALF);
        return a*HALF+b%HALF;
    }
};
struct Classes {
    vector<int> cell;
    vector<Row> graph;
    int type;
    Classes(const Product& T,int k):cell(H,-1),type(k) {
        // Breadth-first enumeration of each cell from three permutations.
        array<int,32> stack;
        for(int v=0;v<H;v++) if(cell[v]<0) {
            int p=(int)graph.size();
            graph.push_back({-1,-1,-1,-1});
            stack[0]=v;
            cell[v]=p;
            int n=1;
            for(int j=0;j<n;j++) {
                for(int l:{k,2,3}) {
                    int y=T.move(stack[j],l);
                    if(cell[y]<0) {
                        cell[y]=p;
                        stack.at(n++)=y;
                    }
                    assert(cell[y]==p);
                }
            }
        }
        if (type==0) {
            int a=0;
            assert(count(cell.begin(),cell.end(),cell[0])==4);
            Row start;
            for(int i=0;i<4;i++) {
                start[i]=a;
                assert(cell[a]==0);
                a=T.move(a,0);
            }
            sort(start.begin(),start.end());
            assert(a==0&&adjacent_find(start.begin(),start.end())==start.end());
        }
    }
    void connect(const Product& T,const Classes& other) {
        // One cyclic group orbit supplies the rows at all four of its points.
        // Verify the four-cycle partition before using that information.
        vector<bool> used(H);
        for(int x=0;x<H;x++) if(!used[x]) {
            int y=x;
            Row r;
            for(int t=0;t<4;t++){
                assert(!used[y]&&cell[x]==cell[y]);
                used[y]=true;
                r[t]=other.cell[y];
                y=T.move(y,type);
            }
            assert(y==x);
            sort(r.begin(),r.end());
            Row& h=graph[cell[x]];
            if(h[0]==-1) h=r;
            assert(h==r);
        }
        for(const auto& r:graph) assert(r.front()>=0 && r.back()<(int)other.graph.size());
    }
};
int main(int argc,char**argv){
    assert(argc==3);
    int n=atoi(argv[1]),threads=atoi(argv[2]);
    assert(0<=n&&n<=500&&threads>=1&&threads<=16);
    P cs[3],es[3];
    for(int k=0;k<3;k++){
        for(int j=0;j<48;j++){
            int v;cin>>v;
            assert(cin&&v/24==j/24&&v>=0&&v<48);
            (j<24?cs[k]:es[k])[j%24]=v%24;
        }
    }
    Index c(cs[0],cs[1],cs[2],3),e(es[0],es[1],es[2],2);
    Product p{c,e};
    Classes a(p,0),b(p,1);
    a.connect(p,b);
    b.connect(p,a);
    vector<int>().swap(a.cell);
    vector<int>().swap(b.cell);
    cerr<<"From 48 stickers: "<<H<<" product states. Both partitions checked, "
        <<a.graph.size()<<" and "<<b.graph.size()<<" cells."<<endl;
    const size_t pitch=4*n/64+1;
    vector<mp_limb_t> left(a.graph.size()*pitch),right(b.graph.size()*pitch);
    left[0]=1;
    cout<<"0 1"<<endl;
    for(int step=1;step<=2*n;step++){
        auto& g=step%2?b.graph:a.graph;
        const auto& source=step%2?left:right;
        auto& dest=step%2?right:left;
        size_t d=2*step/64+1;
        auto update = [&](int id) {
            mp_limb_t tmp[32];
            for(size_t i=g.size()*id/threads;i<g.size()*(id+1)/threads;i++){
                auto r=g[i];
                auto ptr=[&](int l){return source.data()+pitch*r[l];};
                auto out=dest.data()+pitch*i;
                // NB_j = A NB_(j-1) - c NB_(j-2). Each partial sum fits
                // in 2*j+1 bits by the row sum 4. All entries are nonnegative.
                assert(!mpn_add_n(tmp,ptr(0),ptr(1),d));
                assert(!mpn_add_n(tmp,tmp,ptr(2),d));
                assert(!mpn_add_n(tmp,tmp,ptr(3),d));
                if(step>=2) assert(!mpn_submul_1(tmp,out,d,step==2?4:3));
                copy_n(tmp,d,out);
            }
        };
        vector<thread> pool;
        for(int t=1;t<threads;t++) pool.emplace_back(update,t);
        update(0);
        for(auto& t:pool) t.join();
        if(!(step%2)){
            cout<<step/2;
            for(size_t i=d;i>0;i--) cout<<' '<<left[i-1];
            cout<<endl;
        }
        if(step%200==0) cerr<<"Non-backtracking half-degree "<<step/2<<" verified"<<endl;
    }
}
