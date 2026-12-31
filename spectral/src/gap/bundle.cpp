// The nine Fourier components for the extra two-face Gram terms are
// processed in triples when the three active charges occur equally often.
// Each block uses the 336 corner permutation cosets.
#include "signed.hpp"
using namespace rb;
using namespace rb::sp;
using Step=array<int,9>;
constexpr int J3=2177280;
struct Bundle {
    Wave w;
    Active act;
    array<int,2> inactive{};
    vector<Step> ct,et,phase;
    vector<array<short,9>> ep;
    int nc()const{return int(ct.size());}
    int ne()const{return int(et.size());}
    I n()const{return I(nc())*ne();}
    int copies()const{return w.k==52?3:1;}
    Bundle(Wave t,int beta):w(t){
        int h=0;
        for(int j=0;j<8;++j)if(find(act.cs.begin(),act.cs.end(),j)==act.cs.end())inactive.at(h++)=j;
        assert(h==2&&beta>=0&&beta<9/copies());
        corners(beta);edges();
        assert(n()*(9/copies())==I(w.dim())*J3);
    }
    void corners(int beta){
        auto gen=generators(2);
        vector<Corners> perm{Cube{}.c};
        for(int i=0;i<int(perm.size());++i)for(int m:gen){
            Cube x;x.c=perm[i];
            auto p=(x*rb::move[m]).c;
            for(auto& v:p)v&=7;
            if(find(perm.begin(),perm.end(),p)==perm.end())perm.push_back(p);
        }
        assert(perm.size()==120);
        auto canon=[&](Corners a){
            for(auto& v:a)v&=7;
            Corners z=a;
            for(auto& p:perm){
                Corners b;
                for(int j=0;j<8;++j)b[j]=p[a[j]];
                if(b<z)z=b;
            }
            return z;
        };
        vector<Corners> cs{Cube{}.c};map<Corners,int> id;id[cs[0]]=0;
        int cc=w.cc()*copies();
        for(int i=0;i<int(cs.size());++i){
            Cube x;x.c=cs[i];ct.resize((i+1)*cc);phase.resize((i+1)*cc);
            for(int m=0;m<9;++m){
                auto y=x*rb::move[m];auto c=canon(y.c);
                auto [it,add]=id.emplace(c,int(cs.size()));if(add)cs.push_back(c);
                Cube q;q.c=c;
                auto h=(y*q.inv()).c;
                CP p=act.cperm(h),t=act.twist(h);
                for(int l:inactive)assert((h[l]&7)==l);
                int base=beta%3*(h[inactive[0]]/8)+beta/3*(h[inactive[1]]/8);
                for(int j=0;j<w.cc();++j){
                    if(copies()==3){
                        // Keep all three representatives of this charge,
                        // with inactive charges (beta,0).
                        CP ch=digits(w.tags[j]);int u=w.act(j,p);
                        CP dest=digits(w.tags[u]);
                        int shift=ch.at(find(p.begin(),p.end(),5)-p.begin());
                        for(int v=0;v<6;++v)assert(ch[v]==(dest[p[v]]+shift)%3);
                        for(int z=0;z<3;++z){
                            ct[i*cc+3*j+z][m]=it->second*cc+3*u+(z+shift)%3;
                            int ph=inner_product(ch.begin(),ch.end(),t.begin(),base)%3;
                            phase[i*cc+3*j+z][m]=ph;
                            for(auto& v:ch)v=(v+1)%3;
                        }
                        continue;
                    }
                    CP ch=w.normalized(j);int u=w.act(j,p);
                    for(int v=0;v<6;++v)assert(ch[v]==w.normalized(u)[p[v]]);
                    ct[i*cc+j][m]=it->second*cc+u;
                    int ph=inner_product(ch.begin(),ch.end(),t.begin(),base)%3;
                    phase[i*cc+j][m]=ph+3*w.neg(j,p);
                }
            }
        }
        assert(cs.size()==336);
        for(int i=0;i<nc();++i)for(int m=0;m<9;++m){
            auto j=ct[i][m];assert(ct.at(j)[im(m)]==i);
            auto a=phase[i][m],b=phase[j][im(m)];assert(a/3==b/3&&(a+b)%3==0);
        }
    }
    void edges(){
        using Places=array<int,5>;
        vector<int> out;
        for(int j=0;j<12;++j){
            if(find(act.es.begin(),act.es.end(),j)!=act.es.end())continue;
            if((rb::move[3].e[j]&15)!=j)out.push_back(j);
        }
        assert(out.size()==3&&w.edge>=1);
        map<Places,int> ids;vector<Places> es;
        for(int j=0;j<w.ec();++j){
            Places x{out[0],out[1],out[2],act.es[j%7],-1};
            if(w.edge>=2){auto t=w.tagged(j);x[3]=act.es[t[0]];x[4]=act.es[t[1]];}
            ids[x]=j;es.push_back(x);
        }
        for(int j=0;j<int(es.size());++j){
            Step row;
            for(int m=0;m<9;++m){
                auto y=es[j];
                for(auto& t:y)if(t>=0)t=rb::move[im(m)].e[t]&15;
                bool odd=(y[4]>=0&&y[3]>y[4]);
                if(odd)swap(y[3],y[4]);
                auto [it,add]=ids.emplace(y,int(es.size()));if(add)es.push_back(y);
                int v=it->second;
                row[m]=(odd&&w.edge==3)?~v:v;
            }
            et.push_back(row);
        }
        assert(ne()==720*w.ec()&&ne()<32768);
        ep.resize(ne());
        for(int i=0;i<ne();++i)for(int m=0;m<9;++m){
            int t=et[i][m],j=t<0?~t:t;
            assert(et.at(j)[im(m)]==(t<0?~i:i));ep[i][m]=short(t);
        }
    }
};
struct Power:Bundle{
    int nt;I M;
    vector<Xi> a,b;
    Power(Wave w,int h,int th,int shift):Bundle(w,h),nt(th),M(1LL<<shift),a(n()),b(n()){
        for(int i=0;i<w.cc();++i)for(int j=0;j<w.ec();++j){
            auto y=w.val[i*w.ec()+j];
            for(int z=0;z<copies();++z)
                a[(i*copies()+z)*ne()+j]={rnd(Int(M)*y.a,D),rnd(Int(M)*y.b,D)};
        }
    }
    double t0=now();
    void measure(int it,const char* flag){
        Z ss=0;
        for(auto x:a){Z h=x.norm();assert(~Z(0)-ss>=h);ss+=h;}
        cout<<flag<<" "<<it<<" "<<show(ss)<<" "<<setprecision(10)<<sqrt(double(ss)*J3*w.coef)/M<<" "<<now()-t0<<endl;
    }
    template<int stage,bool signs,bool tight>void step(){
        parallel_for(nc(),nt,[&](int i,int){
            const Xi *p[9];
            int r[9];I weight[9];
            for(int m=0;m<9;++m){
                p[m]=a.data()+I(ct[i][m])*ne();
                r[m]=(3-phase[i][m]%3)%3;
                weight[m]=(phase[i][m]<3?1:-1)*(1+(m>=6));
            }
            auto x=a.data()+I(i)*ne(),y=b.data()+I(i)*ne();
            // b=992/1120=31/35, X=(35*sum-116*x)/256.
            // The propagated coordinate range is checked at every step.
            auto next=[](I sum,I old,I back){
                if constexpr(tight){
                    // b=249/277, X=(277*sum-940*x)/2048.
                    if constexpr(stage==1)return (277*sum-940*old+1024)>>11;
                    if constexpr(stage==2)return ((277*sum-940*old+512)>>10)-back;
                }
                if constexpr(stage==1)return (35*sum-116*old+128)>>8;
                if constexpr(stage==2)return ((35*sum-116*old+64)>>7)-back;
                return (sum+(sum<0?-6:6))/12;
            };
            for(int j=0;j<ne();++j){
                auto idx=ep[j];I sa=0,sb=0;
                #pragma clang loop unroll(full)
                for(int m=0;m<9;++m){
                    int u=idx[m];
                    I coeff=weight[m];
                    if constexpr(signs)if(u<0){u=~u;coeff=-coeff;}
                    auto t=p[m][u].rot(r[m]);
                    sa+=t.a*coeff;sb+=t.b*coeff;
                }
                auto z=Xi{next(sa,x[j].a,y[j].a),next(sb,x[j].b,y[j].b)};
                constexpr I bound=(I(1)<<(tight?50:53));
                assert(-bound<z.a&&z.a<bound&&-bound<z.b&&z.b<bound);
                y[j]=z;
            }
        });
        a.swap(b);
    }
    template<bool sign,bool tight>void compute(int k,int h,int m,int fin){
        cout<<"index "<<k<<" beta "<<h<<" b "<<(tight?"249/277":"31/35")<<" m "<<m<<" f "<<fin<<" M "<<M<<" N "<<n()<<" d "<<w.coef<<endl;
        for(auto x:a){
            constexpr I bound=(I(1)<<(tight?50:53));
            assert(-bound<x.a&&x.a<bound&&-bound<x.b&&x.b<bound);
        }
        measure(0,"cheb");step<1,sign,tight>();
        for(int j=2;j<=m;++j){
            step<2,sign,tight>();
            if(j==m||j%10==0)measure(j,"cheb");
        }
        for(int j=1;j<=fin;++j){
            step<3,sign,tight>();
            if(j==fin||j%10==0)measure(j,"power");
        }
    }
};
int main(int argc,char**argv){
    if(argc!=9&&(argc!=10||string(argv[9])!="tight"))return 1;
    init_cube();
    auto vs=waves(argv[1]);
    int j=atoi(argv[2]),lo=atoi(argv[3]),end=atoi(argv[4]),nt=atoi(argv[5]),m=atoi(argv[6]),fin=atoi(argv[7]),s=atoi(argv[8]);
    assert(s>=1&&s<=50&&j>=7&&j<=int(vs.size())&&m>=2&&0<=lo&&lo<end&&end<=(j==15?3:9));
    for(int i=lo;i<end;++i){
        Power h(vs.at(j-1),i,nt,s);
        if(argc==10){
            if(h.w.edge==3)h.compute<true,true>(j,i,m,fin);
            else h.compute<false,true>(j,i,m,fin);
        }else{
            if(h.w.edge==3)h.compute<true,false>(j,i,m,fin);
            else h.compute<false,false>(j,i,m,fin);
        }
    }
}
