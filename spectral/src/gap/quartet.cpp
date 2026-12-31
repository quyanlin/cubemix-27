#include "../spectrum/modes.hpp"
using namespace rb;
using namespace rb::sp;
using T=array<int,12>;
using L=vector<int>;
struct Module{
    vector<T> arcs;
    vector<L> syms,labels;
    template<class A,class F,class H>
    void orbit(A root,F action,H map_from_sym){
        map<A,int> ids;
        vector<A> states{root};
        ids[root]=0;
        for(int j=0;j<int(states.size());++j){
            T t;
            for(int m=0;m<12;++m){
                auto y=action(states[j],m);
                auto [it,b]=ids.emplace(y,int(states.size()));
                if(b)states.push_back(y);
                t[m]=it->second;
            }
            arcs.push_back(t);
        }
        if constexpr(is_same_v<A,L>)labels=states;
        for(auto& s:spatial)if(s.p[2]==2){
            L g;
            for(auto& x:states)g.push_back(ids.at(map_from_sym(x,s)));
            syms.push_back(g);
        }
    }
    int n()const{return int(arcs.size());}
};
Module corners(int k){
    Module a;
    if(k==4){
        // Oriented corners, represented by the position and the normal
        // axis of the distinguished sticker.
        using Label=array<int,2>;
        auto rot=[](Label l,int m){
            int i=l[0],p=l[1];
            int r=(cgeo(i)>> (m/6))&1;
            if(r==(m/3)%2){
                int ax=m/6;
                if(m%3!=1&&p!=ax)p=3-p-ax;
            }
            return Label{rb::move[im(m)].c[i]&7,p};
        };
        a.orbit(Label{0,0},rot,[](Label x,Spatial s){return Label{s.corner(x[0]),s.p[x[1]]};});
        assert(a.n()==24);
    }else{
        auto gen=generators(2);
        vector<Corners> h{Cube{}.c};
        for(int i=0;i<int(h.size());++i)for(int m:gen){
            Cube y;y.c=h[i];auto x=(y*rb::move[m]).c;
            for(auto& t:x)t&=7;
            if(find(h.begin(),h.end(),x)==h.end())h.push_back(x);
        }
        assert(h.size()==120);
        auto canon=[&](Corners x){
            Corners z=x;
            for(auto& y:h){
                Corners b;for(int i=0;i<8;++i)b[i]=y[x[i]];
                if(b<z)z=b;
            }
            return z;
        };
        a.orbit(Cube{}.c,[&](Corners x,int m){
            Corners y;for(int i=0;i<8;++i)y[i]=x[rb::move[m].c[i]&7];
            return canon(y);
        },[&](Corners x,Spatial s){
            Corners y;for(int i=0;i<8;++i)y[s.corner(i)]=x[i];
            return canon(y);
        });
        assert(a.n()==336);
    }
    return a;
}
Module edges(int k){
    Module a;L root(k);iota(root.begin(),root.end(),0);
    a.orbit(root,[](L x,int m){
        for(auto& i:x)i=rb::move[im(m)].e[i]&15;
        return x;
    },[](L x,Spatial s){for(auto& i:x)i=s.edge(i);return x;});
    assert(a.n()==(k==2?132:11880));
    return a;
}
struct DSU{
    L p;
    DSU(int n):p(n){iota(p.begin(),p.end(),0);}
    int at(int j){return j==p[j]?j:p[j]=at(p[j]);}
    void join(int a,int b){a=at(a);b=at(b);p[max(a,b)]=min(a,b);}
};
constexpr I M=I(1)<<40;
constexpr I p=996,q=1108;
static_assert(3*p+q==4096);
void run(int k,int m,int th){
    auto c=corners(k),e=edges(k);
    int n=c.n()*e.n();
    vector<T> op(n);
    for(int i=0;i<n;++i)for(int j=0;j<12;++j)
        op[i][j]=c.arcs[i/e.n()][j]*e.n()+e.arcs[i%e.n()][j];
    for(int i=0;i<n;++i)for(int j=0;j<12;++j)assert(op[op[i][j]][im(j)]==i);
    DSU d(n);
    auto merge=[&](L x){
        auto v=x;sort(v.begin(),v.end());
        for(int i=0;i<n;++i){
            assert(v[i]==i);
            T y=op[i];for(int& a:y)a=x[a];
            T z=op[x[i]];
            sort(y.begin(),y.end());sort(z.begin(),z.end());assert(y==z);
            d.join(i,x[i]);
        }
    };
    for(int j=0;j<16;++j){
        L x(n);
        for(int i=0;i<n;++i)x[i]=c.syms[j][i/e.n()]*e.n()+e.syms[j][i%e.n()];
        merge(x);
    }
    // Permuting labels of the same orbit commutes with every move.
    // Find every such permutation by propagating the image of state 0.
    // Adjacent swaps of edge labels suffice.
    map<L,int> ids;
    for(int i=0;i<e.n();++i)ids[e.labels[i]]=i;
    for(int h=1;h<k;++h){
        L r(e.n()),x(n);
        for(int i=0;i<e.n();++i){
            auto t=e.labels[i];swap(t[h-1],t[h]);r[i]=ids.at(t);
        }
        for(int i=0;i<n;++i)x[i]=i/e.n()*e.n()+r[i%e.n()];
        merge(x);
    }
    {
        auto& mod=c;
        for(int seed=1;seed<mod.n();++seed){
            L r(mod.n(),-1);r[0]=seed;
            bool ok=true;
            for(int j=0;j<mod.n()&&ok;++j)for(int z=0;z<12;++z){
                int a=mod.arcs[j][z],b=mod.arcs[r[j]][z];
                if(r[a]<0)r[a]=b;
                else if(r[a]!=b){ok=false;break;}
            }
            if(ok){
                L x(n);
                for(int i=0;i<n;++i)x[i]=r[i/e.n()]*e.n()+i%e.n();
                merge(x);
            }
        }
    }
    L wt(n),starts;
    for(int j=0;j<n;++j)if(!wt[d.at(j)]++)starts.push_back(d.at(j));
    cout<<"module "<<k<<" N "<<n<<" orbits "<<starts.size()<<" M "<<M<<" p "<<p<<" q "<<q<<" m "<<m<<endl;
    vector<Z> results(starts.size());
    double start=now();
    parallel_for(int(starts.size()),th,[&](int row,int){
        int src=starts[row];
        vector<I> a(n),b(n);
        // k=4: subtract delta_C times a sum of single-edge functions.
        // k=2: subtract arbitrary pure C plus pure single-edge functions.
        const int w=12*(12-k);
        auto& root=e.labels[src%e.n()];
        L coeff(e.n(),0);
        for(int i=0;i<e.n();++i)
            for(int j=0;j<k;++j)for(int t=0;t<k;++t)
                coeff[i]+=11*((j==t)*(12-k)+1)*(12*(e.labels[i][j]==root[t])-1);
        for(int i=0;i<n;++i){
            bool base=i/e.n()==src/e.n();
            int u=coeff[i%e.n()];
            Int numerator=k==4?(base?(w+u)*c.n():0):(base?w*c.n():0)+u;
            a[i]=(i==src?M:0)-rnd(Int(M)*numerator,Int(w)*n);
        }
        for(int it=1;it<=m;++it){
            Int total=0;
            for(int i=0;i<n;++i){
                I sum=0;
                for(int j:op[i])sum+=a[j];
                I x=q*sum+2*(q-3*p)*a[i];
                I y=it==1?((x+4096)>>13):((x+2048)>>12)-b[i];
                assert(std::abs(y)<(I(1)<<45));b[i]=y;total+=y;
            }
            I off=rnd(total,n);
            for(auto& y:b)y-=off;
            a.swap(b);
        }
        Z ss=0;for(auto y:a)ss+=Z(y)*y;
        assert(ss<=~Z(0)/wt[src]);
        results[row]=ss*wt[src];
    });
    Z ss=0;for(auto x:results){assert(~Z(0)-ss>=x);ss+=x;}
    cout<<"norm "<<show(ss)<<" "<<sqrt(double(ss))/M<<" "<<now()-start<<endl;
}
int main(int argc,char**argv){
    if(argc!=4)return 1;
    init_cube();
    int k=atoi(argv[1]);
    assert(k==2||k==4);
    run(k,atoi(argv[2]),atoi(argv[3]));
}
