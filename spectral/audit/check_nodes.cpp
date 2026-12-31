// Check the interpolation-node construction from integer moments, without an eigensolver.
// Arguments are long.dat and ru.nodes, in that order.
#ifdef NDEBUG
#error Enable assertions for the exact sign tests.
#endif
#include <gmpxx.h>
#include <cassert>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <vector>
using Z=mpz_class;
using Poly=std::vector<Z>;
Z dot(const Poly &p, const Poly &mu, int k){
    Z out=0;
    for(size_t j=0; j<p.size(); ++j) mpz_addmul(out.get_mpz_t(),p[j].get_mpz_t(),mu.at(j+k).get_mpz_t());
    return out;
}
int main(int argc,char**argv){
    if(argc!=3){ std::cerr<<"Expected long.dat and ru.nodes\n"; return 2; }
    std::ifstream input(argv[1]), data(argv[2]);
    assert(input && data);
    Z scale,u,x;
    data>>scale>>u;
    Poly nodes;
    while(data>>x)nodes.push_back(x);
    const int n=212;
    assert(nodes.size()==n && scale==Z("1"+std::string(64,'0')) && u*100000000==scale*1223670361);
    Poly m,mu;
    std::string row;
    while(std::getline(input,row)){
        std::istringstream r(row);
        int i=-1; r>>i;
        assert(i==(int)m.size());
        int bits=0;
        Z a=0,b;
        while(r>>b){a+=b<<bits; bits+=64;}
        m.push_back(a);
    }
    assert(m.size()==501 && m.at(0)==1 && m.at(1)==4);
    for(int i=0;i<2*n;++i) mu.push_back(100000000*m[i+1]-1223670361*m[i]);
    // For L(x^i)=mu[i], cur has degree k, with L(cur x^i)=0 for i<k.
    // Nonzero L(cur x^k) at k=0,...,211 proves nonsingularity in this basis.
    // The recurrence merely proposes the polynomials. Each one is checked.
    // Generate integer multiples of the monic orthogonal polynomials by a
    // fraction-free three-term recurrence for this signed moment functional.
    Poly prev,cur{1};
    for(int k=0;k<=n;++k){
        assert(cur.size()==size_t(k+1) && cur[k]!=0);
        for(int i=0;i<k;++i)assert(dot(cur,mu,i)==0);
        if(k==n)break;
        Z d=cur[k],c=k?cur[k-1]:0,t=dot(cur,mu,k),v=dot(cur,mu,k+1);
        assert(t!=0);
        Z a=t*d,b=d*v+t*c,c2=t*t,den=d*d;
        Poly next(k+2);
        for(int j=0;j<=k;++j){
            next[j+1]+=a*cur[j]; next[j]-=b*cur[j];
            if(j<k)next[j]-=c2*prev[j];
        }
        for(auto &w:next){
            assert(mpz_divisible_p(w.get_mpz_t(),den.get_mpz_t()));
            mpz_divexact(w.get_mpz_t(),w.get_mpz_t(),den.get_mpz_t());
        }
        prev.swap(cur);cur.swap(next);
    }
    // Determine signs exactly on either side of each rounding interval.
    Poly q=cur;
    Z factor=1;
    for(int k=n;k>=0;--k){q[k]*=factor;factor*=2*scale;}
    auto sign=[&](const Z&z){Z y=q[n];for(int k=n-1;k>=0;--k)y=y*z+q[k];return sgn(y);};
    for(int i=0;i<n;++i){
        assert(!i || nodes[i]-nodes[i-1]>1);
        assert((nodes[i]<u)==(i<199) && nodes[i]!=u);
        assert(sign(2*nodes[i]-1)*sign(2*nodes[i]+1)==-1);
    }
    std::cout<<"Checked nonsingularity, all 212 exact moment conditions and 212 disjoint sign changes. All nodes round correctly to 64 decimal places.\n";
}
