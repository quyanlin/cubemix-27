// Norm of a sum of positive semidefinite Gram kernels on <R,U>.
#include "signed.hpp"
using namespace rb;
using namespace rb::sp;
constexpr int N=73483200,NE=2520;
// Sums of squares in radix 2^32. Store the seven convolution columns
// without carrying, then recombine in arbitrary precision in Python.
// The maximum number of terms per column is < 4 * N, each below 2^64.
// The Parseval check also has a factor at most 3, so 128 bits suffice.
struct ExactSquares{
    array<Z,7> columns{};
    void add(Int v, unsigned factor=1){
        assert(v>-(Int(1)<<116) && v<(Int(1)<<116));
        Z u= v<0 ? Z(-v):Z(v);
        uint32_t w[4];
        for(int j=0;j<4;++j)w[j]=uint32_t(u>>(32*j));
        for(int j=0;j<4;++j)for(int k=j;k<4;++k)
            columns[j+k]+=Z(w[j])*w[k]*factor*(j==k?1:2);
    }
    void merge(const ExactSquares& other){
        for(int j=0;j<7;++j){
            assert(~Z(0)-columns[j]>=other.columns[j]);
            columns[j]+=other.columns[j];
        }
    }
    void print(const char *name)const{
        cout<<name;
        for(auto c:columns)cout<<" "<<show(c);
        cout<<endl;
    }
};
struct Charts{
    vector<Corners> perms;
    vector<array<int,243>> row;
    vector<EP> all_e;
    Active act;
    Charts(){
        map<Corners,int> idx,pi;
        auto gen=generators(2);
        vector<Corners> c{Cube{}.c};idx[c[0]]=0;
        for(int i=0;i<int(c.size());++i){
            for(int m:gen){
                Cube x;x.c=c[i];auto y=(x*rb::move[m]).c;
                if(idx.emplace(y,int(c.size())).second)c.push_back(y);
            }
            auto y=c[i];for(auto&u:y)u&=7;
            auto [it,added]=pi.emplace(y,int(perms.size()));
            if(added){
                perms.push_back(y);row.emplace_back();row.back().fill(-1);
            }
            auto q=act.twist(c[i]);
            assert(accumulate(q.begin(),q.end(),0)%3==0);
            q[5]=0;
            int &v=row.at(it->second).at(code(q));assert(v==-1);v=i;
        }
        assert(c.size()==29160&&row.size()==120);
        vector<Edges> e{Cube{}.e};
        map<Edges,int> ei;ei[e[0]]=0;
        all_e.resize(5040);int r[2]={0,2520};
        for(int i=0;i<int(e.size());++i){
            for(int m:gen){
                Cube x;x.e=e[i];auto y=(x*rb::move[m]).e;
                if(ei.emplace(y,int(e.size())).second)e.push_back(y);
            }
            int p=perm_par(e[i],15);
            all_e.at(r[p]++)=act.eperm(e[i]);
        }
        assert(e.size()==5040&&r[0]==2520&&r[1]==5040);
    }
    void run(const vector<Wave>& modes,int nt){
        using Pairs=array<int,21>;
        vector<Pairs> labels(5040),neg(5040);
        for(int i=0;i<5040;++i)for(int j=0;j<21;++j){
            auto [a,b]=Wave::tagged(j);
            int p=all_e[i][a],q=all_e[i][b];
            labels[i][j]=Wave::label(p,q);
            neg[i][j]=p>q;
        }
        array<ExactSquares,120> direct{},parseval{};
        array<int,243> negq{};
        for(int j=0;j<243;++j){
            for(int d=1;d<=81;d*=3)negq[j]+=((3-(j/d)%3)%3)*d;
        }
        for(int i=0;i<243;++i)assert(negq[negq[i]]==i);
        parallel_for(120,nt,[&](int i,int){
            auto cp=act.cperm(perms[i]);
            int par=perm_par(perms[i],7);
            struct Term {int tag,edge;vector<EB> v;};
            vector<Term> coeff;
            for(const auto& m:modes){
                int w=m.ec();
                for(int j=0;j<m.cc();++j){
                    int h=m.act(j,cp);
                    Term t{m.k?m.tags[j]:0,m.edge,vector<EB>(w*w)};
                    for(int q=0;q<w;++q)for(int u=0;u<w;++u)
                        t.v[q*w+u]=m.val[h*w+u].dot(m.val[j*w+q])*(m.neg(j,cp)?-m.coef:m.coef);
                    coeff.push_back(t);
                }
            }

            for(int e=0;e<NE;++e){
                int j=e+NE*par;
                const auto& ep=all_e[j];const auto& l=labels[j];const auto& s=neg[j];
                array<EB,243> v{};
                v[0]={Int(D)*D,0};
                for(const auto& t:coeff){
                    EB h{};
                    if(t.edge==0)h=t.v[0];
                    if(t.edge==1)for(int q=0;q<7;++q)h=h+t.v[q*7+ep[q]];
                    if(t.edge==2)for(int q=0;q<21;++q)h=h+t.v[q*21+l[q]];
                    if(t.edge==3)for(int q=0;q<21;++q){
                        auto a=t.v[q*21+l[q]];h=s[q]?h-a:h+a;
                    }
                    v[t.tag]=v[t.tag]+h;
                }
                // The real-part transform has coefficients
                // (v[q] + conjugate(v[-q])) / 2.  Sum four times the
                // squared Eisenstein norms of the numerators.
                for(int q=0;q<243;++q){
                    EB z=v[q]+v[negq[q]].conj();
                    parseval[i].add(2*z.a-z.b);
                    parseval[i].add(z.b,3);
                }
                for(int d=1;d<243;d*=3)for(int j=0;j<243;j+=3*d)
                    for(int l=j;l<j+d;++l){
                        auto u=v[l],y=v[l+d],t=v[l+2*d];
                        v[l]=u+y+t; v[l+d]=u+y.rot(1)+t.rot(2); v[l+2*d]=u+y.rot(2)+t.rot(1);
                    }
                for(auto& h:v)direct[i].add(2*h.a-h.b);
            }
        });
        ExactSquares a,b;
        for(int i=0;i<120;++i){a.merge(direct[i]);b.merge(parseval[i]);}
        a.print("direct");
        b.print("parseval");
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    init_cube();
    auto v=waves(argv[1]);
    Charts h;h.run(v,atoi(argv[2]));
}
