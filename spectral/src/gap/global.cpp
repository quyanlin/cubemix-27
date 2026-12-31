// Induction from the four-face subgroup. Fourier transform the even edge
// flips, retaining one distinguished unoriented edge and an oriented corner.
#include "../spectrum/modes.hpp"
using namespace rb;
using namespace rb::sp;
using L=vector<int>;
using Arc=array<int,18>;
constexpr I M=I(1)<<38;
struct DSU {
    L p;
    DSU(int n):p(n){iota(p.begin(),p.end(),0);}
    int at(int j){return j==p[j]?j:p[j]=at(p[j]);}
    void join(int i,int j){i=at(i);j=at(j);p[max(i,j)]=min(i,j);}
};
inline int slot(int j){return j>=0?j:~j;}
struct Module {
    int k,flag,n;
    using Edge=pair<int,int>;
    vector<Edge> es;
    map<Edge,int> ids;
    vector<Arc> W;
    int ne()const{return int(es.size());}
    int id(int c,int r,int mask,int mark)const{return (c*3+r)*ne()+ids.at({mask,mark});}
    L slice,start,weight;
    // Signed partitions of the corner positions into two sets of four.
    // The second label is the edge-flip character, modulo complement.
    explicit Module(int k):k(k),flag(2){
        auto add=[&](int x,int y){ids[{x,y}]=ne();es.push_back({x,y});};
        for(int x=1;x<256;x+=2)if(popcount(unsigned(x))==4)
            for(int y=0;y<4096;++y)
                if(popcount(unsigned(y))==k&&(k!=6||(y&1)))add(x,y);
        auto lookup=[&](int x,int y){
            if(!(x&1))x^=255;
            if(k==6&&!(y&1))y^=4095;
            return ids.at({x,y});
        };
        n=ne();W.resize(n);
        for(int i=0;i<n;++i){
            auto [x,y]=es[i];
            for(int m=0;m<18;++m){
                auto& a=rb::move[im(m)];
                int u=0,v=0,neg=(m%3!=1);
                for(unsigned h=x;h;h&=h-1)u|=1<<(a.c[countr_zero(h)]&7);
                for(unsigned h=y;h;h&=h-1){
                    int w=a.e[countr_zero(h)];
                    v|=1<<(w&15);neg^=w>>4;
                }
                int j=lookup(u,v);W[i][m]=neg?~j:j;
            }
        }
        for(int i=0;i<n;++i)for(int m=0;m<18;++m){
            int v=W[i][m];
            assert(W.at(slot(v))[im(m)]==(v<0?~i:i));
        }
        DSU d(n);
        for(auto& s:spatial){
            L g(n);
            for(int i=0;i<n;++i){
                auto [x,y]=es[i];int u=0,v=0;
                for(unsigned h=x;h;h&=h-1)u|=1<<s.corner(countr_zero(h));
                for(unsigned h=y;h;h&=h-1)v|=1<<s.edge(countr_zero(h));
                g[i]=lookup(u,v);
            }
            L sorted=g;sort(sorted.begin(),sorted.end());
            for(int i=0;i<n;++i){
                assert(sorted[i]==i);
                auto u=W[i],v=W[g[i]];
                for(int& j:u)j=j<0?~g[~j]:g[j];
                sort(u.begin(),u.end());sort(v.begin(),v.end());assert(u==v);
                d.join(i,g[i]);
            }
        }
        weight.resize(n);
        for(int i=0;i<n;++i)if(!weight[d.at(i)]++)start.push_back(d.at(i));
    }
    Module(int k,int flag):k(k),flag(flag) {
        for(int u=0;u<4096;++u)if(popcount(unsigned(u))==k)
            for(int j=0;j<12;++j)if((u>>j&1)==flag){
                ids[{u,j}]=ne();es.push_back({u,j});
            }
        n=24*ne();
        W.resize(n);slice.resize(n);
        for(int i=0;i<n;++i){
            auto [b,e]=es[i%ne()];
            if(k==1)slice[i]=countr_zero(unsigned(b))/4;
            int x=i/ne(),c=x/3,r=x%3;
            for(int m=0;m<18;++m){
                auto& a=rb::move[im(m)];
                int mask=0,neg=0;
                for(unsigned h=b;h;h&=h-1){
                    int y=a.e[countr_zero(h)];
                    mask|=1<<(y&15);neg^=y>>4;
                }
                int q=a.c[c];
                int j=id(q&7,(3+r-q/8)%3,mask,a.e[e]&15);
                W[i][m]=neg?~j:j;
            }
        }
        for(int i=0;i<n;++i)for(int m=0;m<18;++m){
            int v=W[i][m];
            assert(W.at(slot(v))[im(m)]==(v<0?~i:i));
        }
        if(k==1)for(int i=0;i<n;++i)for(int label=0;label<3;++label){
            int s=0;for(int v:W[i])s+=(v<0?-1:1)*(3*(slice[slot(v)]==label)-1);
            assert(s==16*(3*(slice[i]==label)-1));
        }
        DSU d(n);
        // Simultaneous permutations of axes and signs, and cycling the
        // corner tag. Check the signed arcs and excluded space explicitly.
        for(auto& s:spatial){
            if(s.flip!=0&&s.flip!=1)continue;
            for(int extra=0;extra<2;++extra){
                if(extra && (s.flip!=0||s.p[0]!=0||s.p[1]!=1))continue;
                L g(n);
                for(int i=0;i<n;++i){
                    int x=i/ne(),c=x/3,r=x%3;
                    auto [b,e]=es[i%ne()];
                    int t=0;for(unsigned h=b;h;h&=h-1)t|=1<<s.edge(countr_zero(h));
                    int a=s.corner(c);
                    int y=(r*s.sign()+s.p[0]*pm(a/4)+6+extra)%3;
                    g[i]=id(a,y,t,s.edge(e));
                    if(k==1)assert(slice[g[i]]==s.p[slice[i]]);
                }
                L sorted=g;sort(sorted.begin(),sorted.end());
                for(int i=0;i<n;++i){
                    assert(sorted[i]==i);
                    auto u=W[i],v=W[g[i]];
                    for(int &j:u)j=j<0?~g[~j]:g[j];
                    sort(u.begin(),u.end());sort(v.begin(),v.end());assert(u==v);
                    d.join(i,g[i]);
                }
            }
        }
        weight.resize(n);
        for(int i=0;i<n;++i)if(!weight[d.at(i)]++)start.push_back(d.at(i));
    }
    // An unordered edge pair together with the flip character. Separate
    // transitive summands by the size of the intersection.
    Module(int k,int s,bool):k(k),flag(3+s){
        for(int x=0;x<4096;++x)if(popcount(unsigned(x))==k)
            for(int i=0;i<12;++i)for(int j=0;j<i;++j){
                int pair=(1<<i)|(1<<j);
                if(popcount(unsigned(x&pair))!=s)continue;
                if(k==6&&s==1&&!(x&1))continue;
                ids[{x,pair}]=ne();es.emplace_back(x,pair);
            }
        auto lookup=[&](int x,int p){
            if(k==6&&(s==1?!(x&1):!!(x&p)))x^=4095;
            return ids.at({x,p});
        };
        n=ne();W.resize(n);slice.resize(n);
        for(int i=0;i<n;++i){
            auto [x,p]=es[i];
            if(k==1)slice[i]=countr_zero(unsigned(x))/4;
            for(int m=0;m<18;++m){
                auto& a=rb::move[im(m)];
                int u=0,v=0,neg=0;
                for(unsigned h=x;h;h&=h-1){
                    int w=a.e[countr_zero(h)];
                    u|=1<<(w&15);neg^=w>>4;
                }
                for(unsigned h=p;h;h&=h-1)v|=1<<(a.e[countr_zero(h)]&15);
                int j=lookup(u,v);W[i][m]=neg?~j:j;
            }
        }
        for(int i=0;i<n;++i)for(int m=0;m<18;++m){
            int v=W[i][m];
            assert(W.at(slot(v))[im(m)]==(v<0?~i:i));
        }
        if(k==1)for(int i=0;i<n;++i)for(int label=0;label<3;++label){
            int t=0;for(int v:W[i])t+=(v<0?-1:1)*(3*(slice[slot(v)]==label)-1);
            assert(t==16*(3*(slice[i]==label)-1));
        }
        DSU d(n);
        for(auto& y:spatial){
            L g(n);
            for(int i=0;i<n;++i){
                auto [x,p]=es[i];int a=0,b=0;
                for(unsigned h=x;h;h&=h-1)a|=1<<y.edge(countr_zero(h));
                for(unsigned h=p;h;h&=h-1)b|=1<<y.edge(countr_zero(h));
                g[i]=lookup(a,b);
                if(k==1)assert(slice[g[i]]==y.p[slice[i]]);
            }
            L sorted=g;sort(sorted.begin(),sorted.end());
            for(int i=0;i<n;++i){
                assert(sorted[i]==i);
                auto u=W[i],v=W[g[i]];
                for(int& j:u)j=j<0?~g[~j]:g[j];
                sort(u.begin(),u.end());sort(v.begin(),v.end());assert(u==v);
                d.join(i,g[i]);
            }
        }
        weight.resize(n);
        for(int i=0;i<n;++i)if(!weight[d.at(i)]++)start.push_back(d.at(i));
    }
    template<bool faster>
    void run(int m,int nt){
        auto t=now();
        cout<<"module "<<k<<" mark "<<flag<<" N "<<n<<" orbits "<<start.size()<<" M "<<M<<" b "<<(faster?"31/36":"7/8")<<" m "<<m<<endl;
        vector<Z> norms(start.size());
        parallel_for(int(start.size()),nt,[&](int row,int){
            int src=start[row];
            vector<I>a(n),b(n);
            if(flag!=2&&k==0)for(auto& v:a)v=-rnd(M,n);
            if(flag!=2&&k==1)for(int i=0;i<n;++i)a[i]=-rnd(Int(M)*(3*(slice[src]==slice[i])-1),n);
            a[src]+=M;
            for(int it=1;it<=m;++it){
                Int total=0;
                for(int j=0;j<n;++j){
                    I s=0;
                    #pragma clang loop unroll(full)
                    for(int l=0;l<18;++l){
                        int q=W[j][l];
                        s+=q<0?-a[~q]:a[q];
                    }
                    // X=(2P + 1/3 - 7/8)/(1/3+7/8)=(8 sum -39 I)/87
                    // Or b=31/36, X=(4 sum-19 I)/43.
                    constexpr I den=faster?43:87;
                    I v=faster?4*s-19*a[j]:8*s-39*a[j];
                    if(it>1)v*=2;
                    b[j]=(v+(v<0?-den/2:den/2))/den-(it==1?0:b[j]);
                    assert(std::abs(b[j])<(1LL<<50));
                    total+=b[j];
                }
                if(flag!=2&&k==0){
                    I h=rnd(total,n);
                    for(auto& y:b)y-=h;
                }
                a.swap(b);
            }
            Z ss=0;for(auto y:a)ss+=Z(y)*y;
            assert(ss<=~Z(0)/weight[src]);norms[row]=ss*weight[src];
        });
        Z sum=0;for(auto h:norms){assert(~Z(0)-sum>=h);sum+=h;}
        cout<<"norm "<<show(sum)<<" "<<sqrt(double(sum))/M<<" "<<now()-t<<endl;
    }
};
int main(int argc,char**argv){
    if(argc<5||argc>7)return 1;
    string kind=argc>=6?argv[5]:"mark";
    assert(kind=="half"||kind=="mark"||kind=="pairs");
    bool faster=argc==7;
    if(faster)assert(string(argv[6])=="lower");
    init_cube();
    int from=atoi(argv[1]),to=atoi(argv[2]),nt=atoi(argv[3]),m=atoi(argv[4]);
    assert(from>=0&&to<=6&&nt>0&&m>=2);
    for(int k=from;k<=to;++k){
        auto run=[&](Module& g){
            if(faster)g.run<true>(m,nt);
            else g.run<false>(m,nt);
        };
        if(kind=="pairs"){
            for(int s=0;s<=min(2,k);++s)if(k!=6||s<2){
                Module g(k,s,true);run(g);
            }
            continue;
        }
        if(kind=="half"){Module g(k);run(g);continue;}
        for(int flag=0;flag<=1;++flag)if(k!=6||flag)if(k||!flag){
            Module g(k,flag);run(g);
        }
    }
}
