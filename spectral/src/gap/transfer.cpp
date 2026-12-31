// Transfer explicit local Gram terms through <R,L,U>. No irreducibility
// or completeness assumption on the trial representations is needed.
#include "../spectrum/modes.hpp"
using namespace rb;
using namespace rb::sp;
constexpr int index3=2177280;
struct Transfer{
    Mode mode;
    bool uniform;
    Active act;
    vector<array<int,9>> cm,em;
    vector<array<int,9>> phase;
    vector<Corners> cs;
    using Places=array<int,4>;
    vector<Places> es;
    vector<int> inactive,cLabel,eLabel,cPhase,permCorrection;
    int rc,re;
    vector<array<int,3>> ct;vector<array<EB,6>> projection;
    int nc()const{return int(cm.size());}
    int ne()const{return int(em.size());}
    I size()const{return I(nc())*ne();}
    Transfer(const Mode* spec):uniform(!spec){
        if(spec)mode=*spec;
        if(!spec){mode.k=-1;mode.freq=1000000000000000;mode.coef=1;mode.edge=0;mode.tags={0};mode.val={{D,0}};}
        for(int j=0;j<8;++j)
            if(find(act.cs.begin(),act.cs.end(),j)==act.cs.end())inactive.push_back(j);
        corners();
        edges();
        assert(size()==I(index3)*mode.dim());
        for(int i=0;i<nc();++i)for(int m=0;m<9;++m){
            auto j=cm.at(i).at(m);
            assert(cm.at(j).at(im(m))==i);
            if((phase.at(i).at(m)+phase.at(j).at(im(m)))%3!=0){
                cerr<<"bad "<<i<<" "<<j<<" "<<m<<" "<<phase.at(i).at(m)<<" "<<phase.at(j).at(im(m))<<" "<<mode.tags[i%mode.cc()]<<" "<<mode.tags[j%mode.cc()]<<endl;
                for(auto [a,b]:vector<pair<int,int>>{{i,m},{j,im(m)}}){
                    Cube g,h;g.c=cs[a/mode.cc()];h.c=cs[cm[a][b]/mode.cc()];
                    auto y=(g*rb::move[b]*h.inv()).c;
                    for(auto x:y)cerr<<int(x)<<" ";cerr<<endl;
                    for(auto x:act.cperm(y))cerr<<x<<" ";cerr<<endl;
                    for(auto x:act.twist(y))cerr<<x<<" ";cerr<<endl;
                }
                throw runtime_error("phase");
            }
        }
        for(int i=0;i<ne();++i)for(int m=0;m<9;++m)assert(em.at(em[i][m])[im(m)]==i);
        if(uniform)uniformProjection();
        else if(mode.k==0||mode.k==1)markProjection();
    }
    void corners(){
        auto gen=generators(2);
        vector<Corners> perm{Cube{}.c};
        for(int i=0;i<int(perm.size());++i)for(int m:gen){
            Cube x;x.c=perm[i];
            auto p=(x*rb::move[m]).c;
            for(auto& v:p)v&=7;
            if(find(perm.begin(),perm.end(),p)==perm.end())perm.push_back(p);
        }
        assert(perm.size()==120);
        auto canon=[&](const Corners& x){
            Corners a=x;
            for(auto& v:a)if(find(inactive.begin(),inactive.end(),int(v&7))==inactive.end())v&=7;
            Corners z=a;
            for(auto& p:perm){
                Corners b;
                for(int j=0;j<8;++j)b[j]=p[a[j]&7]+(a[j]&24);
                if(b<z)z=b;
            }
            // Lift each corner coset to a legal corner state. The active
            // twists were suppressed by the quotient label.
            int off=0;for(int j:inactive)off+=z[place(z,j)]/8;
            z[place(z,act.cs[5])]+=8*((6-off)%3);
            return z;
        };
        map<Corners,int> id;
        cs.push_back(Cube{}.c);id.emplace(cs[0],0);
        int cc=mode.cc();
        for(int i=0;i<int(cs.size());++i){
            Cube x;x.c=cs[i];cm.resize((i+1)*cc);phase.resize((i+1)*cc);
            for(int m=0;m<9;++m){
                auto y=x*rb::move[m];auto c=canon(y.c);
                auto [it,added]=id.emplace(c,int(cs.size()));
                if(added)cs.push_back(c);
                Cube q;q.c=c;auto h=(y*q.inv()).c;
                for(int j:inactive)assert(h[j]==j);
                assert(accumulate(h.begin(),h.end(),0,[](int z,int w){return z+w/8;})%3==0);
                auto p=act.cperm(h),v=act.twist(h);
                for(int j=0;j<cc;++j){
                    cm[i*cc+j][m]=it->second*cc+(uniform?0:mode.act(j,p));
                    phase[i*cc+j][m]=uniform?0:mode.phase(j,v);
                }
            }
        }
        assert(cs.size()==3024);
    }
    void edges(){
        vector<int> rest;
        for(int j=0;j<12;++j){
            if(find(act.es.begin(),act.es.end(),j)!=act.es.end())continue;
            if((rb::move[3].e[j]&15)!=j)rest.push_back(j);
        }
        assert(rest.size()==3);
        map<Places,int> id;
        for(int k=0;k<mode.ec();++k){
            Places p{rest[0],rest[1],rest[2],mode.edge?act.es[k]:-1};
            id[p]=k;es.push_back(p);
        }
        for(int i=0;i<int(es.size());++i){
            array<int,9> row;
            for(int m=0;m<9;++m){
                auto ps=es[i];
                for(auto& t:ps)if(t>=0)t=rb::move[im(m)].e[t]&15;
                auto [it,add]=id.emplace(ps,int(es.size()));
                if(add)es.push_back(ps);
                row[m]=it->second;
            }
            em.push_back(row);
        }
        assert(ne()==720*mode.ec());
    }
    static int place(const Corners& c,int j){
        for(int i=0;i<8;++i)if((c[i]&7)==j)return i;
        throw runtime_error("missing corner");
    }
    // Each summand depends on two edge positions. Membership in the
    // indicated submodule suffices, optimality is immaterial.
    int kernelE(int e,int base) const {
        constexpr int coeff[2][16]={
            {0,1687,216,-250,-27,0,14,-20,0,0,0,0,0,0,0,15},
            {0,463,42,-110,-13,0,-2,-10,0,0,5,0,0,0,0,9}};
        auto &x=es[e], &y=es[base];
        int t=uniform?3:4, sum=0;
        for(int j=0;j<t;++j)for(int k=0;k<t;++k)if(j!=k){
            auto idx=[&](int v){
                return v==y[j]?0:v==y[k]?1:find(y.begin(),y.begin()+t,v)!=y.begin()+t?2:3;
            };
            sum+=coeff[t-3][4*idx(x[j])+idx(x[k])];
        }
        return sum;
    }
    void uniformProjection(){
        auto kernel=[](int n,int t,auto first,auto cur){
            int den=n*(n-t),v=den;
            for(int j=0;j<t;++j)for(int k=0;k<t;++k)
                v+=(n-1)*((j==k)*(n-t)+1)*(n*(cur[j]==first[k])-1);
            return v;
        };
        rc=8*6*nc();re=30240;
        for(auto& c:cs){
            vector<int> pos;
            for(int j:inactive)pos.push_back(place(c,j));
            int z=kernel(8,2,inactive,pos);
            for(int j:inactive)if((c[j]&7)==j)z+=8*6*8*(3*(c[j]==j)-1);
            cLabel.push_back(z);
            // Also remove the pure corner-permutation component, whose
            // overlap with the first projection is its position-only part.
            bool base=true;for(int j=0;j<8;++j)base&=((c[j]&7)==j);
            permCorrection.push_back((base?rc/9:0)-kernel(8,2,inactive,pos));
        }
        for(int i=0;i<ne();++i)eLabel.push_back(kernelE(i,0));
        assert(accumulate(cLabel.begin(),cLabel.end(),I(0))==rc);
        assert(accumulate(eLabel.begin(),eLabel.end(),I(0))==re);
    }
    void markProjection(){
        auto idx=[](const auto& a,int x){
            auto i=find(a.begin(),a.end(),x);return i==a.end()?-1:int(i-a.begin());
        };
        vector<int> tagged;
        for(int j=0;j<6;++j){
            CP y{};y[j]=1;
            tagged.push_back(mode.k?code(y):j);
        }
        for(auto& c:cs)for(int q:mode.tags){
            int tag=idx(tagged,q);
            int x=place(c,act.cs.at(tag));
            cPhase.push_back(mode.k?(3-c[x]/8)%3:0);
            auto label=[&](int j){int i=idx(act.cs,j);return i<0?-1:idx(mode.tags,tagged[i]);};
            ct.push_back({label(x),label(place(c,inactive[0])),label(place(c,inactive[1]))});
        }
        projection.resize(ne());
        for(int b=0;b<7;++b){
            I sum=0;
            for(int e=0;e<ne();++e){
                int g=kernelE(e,b);sum+=g;
                for(int i=0;i<6;++i){
                    auto v=mode.val.at(7*i+b);
                    projection[e][i]=projection[e][i]+EB{v.a,v.b}*g;
                }
            }
            assert(sum==60480);
        }
        // The marked position has covariance -1/(n-1) with every other
        // marked position. Include the outside coordinates in the projection.
        rc=mode.k==0 ? 5*nc() : nc()/8;
        re=60480;
    }
    Xi value(int c,int e,I scale)const{
        Xi y{};
        if(c<mode.cc() && e<mode.ec())y=mode.val.at(c*mode.ec()+e);
        if(uniform){
            return {I((y.a==D?scale:0)-rnd(Int(scale)*(Int(cLabel[c])*eLabel[e]+Int(permCorrection[c])*(re/ne())),Int(rc)*re)),0};
        }
        if(!ct.empty()){
            EB z{};
            for(int i=0;i<(mode.k?1:3);++i)if(ct[c][i]>=0)
                z=z+projection[e][ct[c][i]]*(mode.k?1:7*(i?1:6));
            z=z.rot(cPhase[c]);
            Int den=Int(rc)*re;
            assert(scale<=D);
            return {rnd(den*y.a-z.a,den*(D/scale)),rnd(den*y.b-z.b,den*(D/scale))};
        }
        return {rnd(Int(scale)*y.a,D),rnd(Int(scale)*y.b,D)};
    }
};
template<bool complex>struct Walk:Transfer{
    using V=conditional_t<complex,Xi,I>;
    int nt;I M;
    vector<V> a,b;
    Walk(const Mode* t,int th,int shift):Transfer(t),nt(th),M(I(1)<<shift),a(size()),b(size()){
        parallel_for(nc(),nt,[&](int i,int){
            auto x=a.data()+I(i)*ne();
            for(int j=0;j<ne();++j){
                Xi u=value(i,j,M);
                if constexpr(complex)x[j]=u;
                else {assert(!u.b);x[j]=u.a;}
            }
        });
    }
    // Subtract only terms in C x E_2 and D. The coefficients need not
    // give an exact projection. Use integer arithmetic for portable logs.
    void remove_exceptional(vector<V>& X){
        using R=Eisen<Int>;
        assert(uniform||mode.k==0||mode.k==1);
        const int corners=uniform?2:(complex?1:3);
        const int orient=complex?1:3, g=corners*orient*8, nmarks=mode.edge?4:3;
        const int e=ne();
        vector<R> sums(I(g)*e),target(I(g)*e);
        vector<array<int,3>> label(nc());
        vector<int> turn(nc());
        for(int i=0;i<nc();++i){
            auto c=cs[i/mode.cc()];
            int r=0;
            if(!uniform){
                CP w{};int z=mode.tags[i%mode.cc()];
                int u=z;
                if constexpr(complex){
                    for(u=0;u<6;++u){
                        w[u]=1;
                        if(z==code(w))break;
                        w[u]=0;
                    }
                }
                label[i][r++]=place(c,act.cs.at(u));
                if constexpr(complex)turn[i]=cPhase.at(i);
            }
            if constexpr(!complex){
                for(int a:inactive){
                    int t=place(c,a);
                    label[i][r]=8*orient*r+t+8*(c[t]/8);
                    ++r;
                }
            }
            assert(r==corners);
            for(int j=0;j<e;++j){
                R h{};
                if constexpr(complex){
                    auto z=X[I(i)*e+j].rot((3-turn[i])%3);
                    h={z.a,z.b};
                }else h={X[I(i)*e+j],0};
                for(int a=0;a<r;++a){
                    auto &z=sums.at(label[i][a]*e+j);
                    z=z+h;
                }
            }
        }
        // A common denominator nc()*scale. Each accumulated input has
        // magnitude <2^77 per component, each target numerator <2^94.
        const int scale=complex ? 1 : 8*corners*(8-corners);
        if constexpr(complex){
            for(size_t j=0;j<sums.size();++j)target[j]=sums[j]*8;
        }else for(int j=0;j<e;++j){
            Int mean=0;
            for(int q=0;q<8*orient;++q)mean+=sums[q*e+j].a;
            for(int x=0;x<8;++x){
                Int c[3]={},z=0;
                for(int a=0;a<corners;++a){
                    for(int b=0;b<orient;++b)
                        c[a]+=sums[(8*(a*orient+b)+x)*e+j].a*8;
                    z+=c[a]-mean;
                }
                for(int a=0;a<corners;++a)for(int b=0;b<orient;++b){
                    int u=(8*(a*orient+b)+x)*e+j;
                    target[u].a=mean*8*(8-corners)+7*corners*((8-corners)*(c[a]-mean)+z);
                    // The active marker only tracks a position. Each of
                    // the inactive corners also has a well-defined twist.
                    if(uniform || a>0)target[u].a+=scale*(sums[u].a*(8*orient)-c[a]);
                }
            }
        }
        constexpr int coeff[2][16]={
            {0,1687,216,-250,-27,0,14,-20,0,0,0,0,0,0,0,15},
            {0,463,42,-110,-13,0,-2,-10,0,0,5,0,0,0,0,9}};
        vector<Xi> out(g*e);
        for(int a=0;a<nmarks;++a)for(int b=a+1;b<nmarks;++b){
            vector<vector<int>> ord(144);
            vector<int> keys;
            for(int i=0;i<e;++i){
                int key=es[i][a]*12+es[i][b];
                if(!ord[key].size())keys.push_back(key);
                ord[key].push_back(i);
            }
            assert(keys.size()==90);
            vector<vector<short>> K(144);
            for(int key:keys){
                int p=key/12,q=key%12;
                for(auto &y:es){
                    auto kernel=[&](int i,int j,int x,int z){
                        auto idx=[&](int v){
                            return v==y[i]?0:v==y[j]?1:find(y.begin(),y.begin()+nmarks,v)!=y.begin()+nmarks?2:3;
                        };
                        return coeff[nmarks-3][4*idx(x)+idx(z)];
                    };
                    K[key].push_back(kernel(a,b,p,q)+kernel(b,a,q,p));
                }
            }
            parallel_for(g,nt,[&](int i,int){
                auto t=target.data()+i*e;
                for(int key:keys){
                    auto c=K[key].data();
                    R s{};
                    // e<=5040 and |c[j]|<=3374, hence <2^119 in total.
                    for(int j=0;j<e;++j)s=s+t[j]*c[j];
                    auto r=[&](Int v){
                        I q=rnd(v,Int(scale)*nc()*(uniform?30240:60480));
                        assert(-(I(1)<<51)<q && q<(I(1)<<51));
                        return q;
                    };
                    Xi val{r(s.a),r(s.b)};
                    for(int j:ord[key]){
                        auto &z=out[i*e+j];z=z+val;
                    }
                }
            });
        }
        parallel_for(nc(),nt,[&](int i,int){
            auto row=X.data()+I(i)*e;
            for(int a=0;a<corners;++a){
                auto p=out.data()+label[i][a]*e;
                for(int j=0;j<e;++j){
                    if constexpr(complex)row[j]=row[j]-p[j].rot(turn[i]);
                    else row[j]-=p[j].a;
                }
            }
        });
        if constexpr(!complex)if(uniform){
            map<Corners,vector<int>> group;
            for(int i=0;i<nc();++i){
                auto p=cs[i];for(auto& x:p)x&=7;
                group[p].push_back(i);
            }
            assert(group.size()==336);
            for(auto& [q,indices]:group){
                assert(indices.size()==9);
                Int z=0;
                for(auto i:indices)for(int j=0;j<e;++j)z+=X[I(i)*e+j];
                I avg=rnd(z,Int(9)*e);
                for(auto i:indices)for(int j=0;j<e;++j)X[I(i)*e+j]-=avg;
            }
        }
        for(auto &u:X){
            auto ok=[](I x){return -(I(1)<<61)<x&&x<(I(1)<<61);};
            if constexpr(complex)assert(ok(u.a)&&ok(u.b));
            else assert(ok(u));
        }
    }
    // A separate pure-corner module on ordered pairs of slots with
    // charges +1 and -1. Track both real Fourier components for the
    // inactive labels, and one complex component for the active tags.
    void remove_pair(vector<V>& X){
        assert((uniform&&!complex)||(complex&&mode.k==5));
        const int e=ne();
        constexpr int bins=complex?1:3;
        vector<EB> sums(64*bins);
        vector<int> counts(64*bins);
        vector<int> label(nc()),turn(nc());
        for(int i=0;i<nc();++i){
            const auto &c=cs[i/mode.cc()];
            int x=-1,y=-1;
            if constexpr(complex){
                int z=mode.tags.at(i%mode.cc());
                for(int p=0;p<6;++p)for(int q=0;q<6;++q)if(p!=q){
                    CP w{};w[p]=1;w[q]=2;
                    if(z==code(w)){
                        assert(x<0);
                        x=place(c,act.cs[p]);y=place(c,act.cs[q]);
                    }
                }
            }else{
                x=place(c,inactive.at(0));y=place(c,inactive.at(1));
            }
            assert(x>=0&&y>=0&&x!=y);
            int h=8*x+y;
            int s=(3+c[x]/8-c[y]/8)%3;
            label[i]=h;
            turn[i]=s;
            int t=complex?h:h*bins+s;
            ++counts[t];
            EB a{};
            for(int j=0;j<e;++j){
                if constexpr(complex){
                    auto z=X[I(i)*e+j];
                    a=a+EB{z.a,z.b};
                }else a.a+=X[I(i)*e+j];
            }
            sums[t]=sums[t]+(complex?a.rot(s):a);
        }
        vector<Xi> sub(64*bins);
        for(int h=0;h<64;++h)if(h/8!=h%8){
            I n=counts[h*bins]*e;assert(n>0);
            if constexpr(complex){
                sub[h]={rnd(sums[h].a,n),rnd(sums[h].b,n)};
            }else{
                int j=h*3;
                assert(n==counts[j+1]*e&&n==counts[j+2]*e);
                Int u=sums[j].a+sums[j+1].a+sums[j+2].a;
                for(int v:{j,j+1})sub[v].a=rnd(3*sums[v].a-u,3*n);
                sub[j+2].a=-sub[j].a-sub[j+1].a;
            }
        }
        for(int i=0;i<nc();++i){
            int h=label[i],s=turn[i];
            for(int m=0;m<9;++m){
                int k=cm[i][m];
                const auto &c=rb::move[m].c;
                int x=place(c,h/8),y=place(c,h%8);
                assert(label[k]==8*x+y);
                assert((turn[k]+phase[i][m]-s-c[x]/8+c[y]/8)%3==0);
            }
            Xi z=complex?sub[h].rot((3-s)%3):sub[3*h+s];
            for(int j=0;j<e;++j){
                auto &u=X[I(i)*e+j];
                auto ok=[](I v){return -(I(1)<<61)<v&&v<(I(1)<<61);};
                if constexpr(complex){
                    u=u-z;assert(ok(u.a)&&ok(u.b));
                }else{
                    u-=z.a;assert(ok(u));
                }
            }
        }
    }
    bool pairwise=false;
    bool recenter=false;
    double t0=now();
    void measure(int it,const char* flag){
        Z ss=0;
        for(auto x:a){
            Z h;
            if constexpr(complex)h=x.norm();
            else h=Z(x)*x;
            assert(~Z(0)-ss>=h);ss+=h;
        }
        cout<<flag<<" "<<it<<" "<<show(ss)<<" "<<setprecision(10)<<sqrt(double(ss)*index3*mode.coef)/M<<" "<<now()-t0<<endl;
    }
    template<I u,I v,I den,bool prev>
    void step(){
        vector<Int> sums(nc());
        parallel_for(nc(),nt,[&](int i,int){
            const V *p[9];for(int m=0;m<9;++m)p[m]=a.data()+I(cm[i][m])*ne();
            const auto r=phase[i];
            auto x=a.data()+I(i)*ne(),y=b.data()+I(i)*ne();
            auto update=[](Int z,I old,I back){
                Int h=Int(rnd(u*z+Int(v)*old,den))-(prev?Int(back):0);
                assert(h>-(Int(1)<<61)&&h<(Int(1)<<61));return I(h);
            };
            Int total=0;
            for(int j=0;j<ne();++j){
                const auto& idx=em[j];
                if constexpr(complex){
                    Int sa=0,sb=0;
                    #pragma clang loop unroll(full)
                    for(int m=0;m<9;++m){
                        auto t=p[m][idx[m]].rot((3-r[m])%3);
                        sa+=Int(t.a)*(1+(m>=6));sb+=Int(t.b)*(1+(m>=6));
                    }
                    y[j]={update(sa,x[j].a,y[j].a),update(sb,x[j].b,y[j].b)};
                }else{
                    Int z=0;
                    #pragma clang loop unroll(full)
                    for(int m=0;m<9;++m)z+=Int(p[m][idx[m]])*(1+(m>=6));
                    y[j]=update(z,x[j],y[j]);total+=y[j];
                }
            }
            sums[i]=total;
        });
        if constexpr(!complex){
            I avg=rnd(accumulate(sums.begin(),sums.end(),Int(0)),size());
            if(avg)parallel_for(nc(),nt,[&](int i,int){
                auto out=b.data()+I(i)*ne();for(int j=0;j<ne();++j)out[j]-=avg;
            });
        }
        a.swap(b);
    }
    template<I p,I q>
    void compute(int m,int fin){
        cout<<"filter "<<p<<" "<<q<<" "<<m<<" "<<fin<<" M "<<M<<" N "<<size()<<" d "<<mode.coef<<" k "<<mode.k<<" s "<<mode.freq<<endl;
        measure(0,"cheb");
        step<q,2*(q-3*p),2*(3*p+q),false>();
        for(int j=2;j<=m;++j){
            step<q,2*(q-3*p),3*p+q,true>();
            // Removed summands lie in the isotypic exclusions, and so
            // contribute exactly zero after projecting the recurrence.
            if(recenter && (j%40==0||j==m)){
                if(uniform||!pairwise){
                    remove_exceptional(a);
                    remove_exceptional(b);
                }
                if(pairwise){remove_pair(a);remove_pair(b);}
            }
            if(j%10==0||j==m)measure(j,"cheb");
        }
        for(int j=1;j<=fin;++j){
            step<1,0,12,false>();
            if(j%5==0||j==fin)measure(j,"power");
        }
    }
    void run(int p,int m,int fin){
        if(p==90888)compute<11361,12500>(m,fin);
        else if(p==999)compute<999,1099>(m,fin);
        else if(p==998)compute<998,1102>(m,fin);
        else if(p==997)compute<997,1105>(m,fin);
        else if(p==996)compute<996,1108>(m,fin);
        else if(p==995)compute<995,1111>(m,fin);
        else if(p==992)compute<992,1120>(m,fin);
        else if(p==914)compute<914,1000>(m,fin);
        else if(p==918)compute<918,1000>(m,fin);
        else if(p==910)compute<910,1000>(m,fin);
        else throw runtime_error("unknown b");
    }
};
int main(int argc,char**argv){
    if(argc!=8 && (argc!=9 || (string(argv[8])!="subtract"&&string(argv[8])!="subtract2")))return 1;
    init_cube();
    auto modes=read_modes(argv[1]);
    int j=atoi(argv[2]),nt=atoi(argv[3]),p=atoi(argv[4]),m=atoi(argv[5]),f=atoi(argv[6]),sh=atoi(argv[7]);
    auto spec=j?&modes.at(j-1):nullptr;
    assert(sh>0&&sh<=59&&m>=2);
    auto test=[&](auto& z){
        z.recenter=(argc==9);
        z.pairwise=z.recenter&&string(argv[8])=="subtract2";
        z.run(p,m,f);
    };
    if(spec&&spec->k){
        Walk<true> z(spec,nt,sh);test(z);
    }else{
        Walk<false> z(spec,nt,sh);test(z);
    }
}
