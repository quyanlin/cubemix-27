// Independent direct sum over 120 * 2520 * 243 elements.
// Input: labelled permutations and integer pairs produced by check_modes.py.
// Each coordinate means x + omega*y. No transform or archive headers.
#include <algorithm>
#include <array>
#include <cassert>
#include <cstdint>
#include <iostream>
#include <numeric>
#include <vector>
#include <gmpxx.h>
using Z=__int128_t;
using U=__uint128_t;
using Triple=std::array<Z,3>;
struct Pair { long long x,y; };
struct Mode {
    int edge,weight,marks,width;
    std::vector<Pair> v;
    std::vector<int> code;
    std::vector<std::vector<int>> to;
};
struct Term {
    int edge,code,width;
    std::vector<Triple> table;
};
struct Action {
    int odd;
    int image[4][21]{};
    int sign[4][21]{};
};
static Z dot(Pair a, Pair b){
    // Twice the real scalar product, before division by 2^100.
    return (2*Z(a.x)-a.y)*b.x+(2*Z(a.y)-a.x)*b.y;
}
static Pair spin(Pair a){return {-a.y,a.x-a.y};}
static int phase(int x,int y){
    int sum=0;
    for(int i=0;i<5;++i){sum+=(x%3)*(y%3); x/=3;y/=3;}
    return sum%3;
}
int main(){
    std::array<int,120> par;
    for(int& p:par)std::cin>>p;
    std::array<Mode,12> modes;
    std::vector<int> characters{0};
    Z mass=Z(1)<<101;
    for(auto& m:modes){
        std::cin>>m.edge>>m.weight>>m.marks>>m.width;
        assert(0<=m.edge&&m.edge<=3&&m.weight>0&&m.weight<=2000);
        assert((0<m.marks&&m.marks<=243&&m.width==std::array<int,4>{1,7,21,21}.at(m.edge)));
        m.v.resize(m.width*m.marks);
        for(auto& v:m.v){
            std::cin>>v.x>>v.y;
            assert(std::abs(v.x)<(1LL<<51)&&std::abs(v.y)<(1LL<<51));
            mass+=m.weight*dot(v,v);
        }
        m.code.resize(m.marks);
        for(auto& q:m.code){
            std::cin>>q;assert(0<=q&&q<243);
            if(std::find(characters.begin(),characters.end(),q)==characters.end())
                characters.push_back(q);
        }
        m.to.assign(120,std::vector<int>(m.marks));
        for(auto& row:m.to)for(int& j:row)std::cin>>j;
    }
    assert(std::cin&&mass<(Z(4556)<<101));
    std::vector<int> chars;
    for(int q:characters)chars.push_back(q);
    for(auto& m:modes)for(auto& q:m.code)
        q=int(std::find(chars.begin(),chars.end(),q)-chars.begin());
    const int nc=int(chars.size());
    std::vector<unsigned char> phi(243*nc);
    for(int t=0;t<243;++t)for(int j=0;j<nc;++j)phi[t*nc+j]=phase(t,chars[j]);

    int num[7][7]{},h=0;
    for(int a=0;a<7;++a)for(int b=a+1;b<7;++b)num[a][b]=num[b][a]=h++;
    std::array<int,7> p{0,1,2,3,4,5,6};
    std::array<std::vector<Action>,2> edges;
    do {
        Action a{}; a.sign[0][0]=1;
        for(int j=0;j<7;++j){
            a.image[1][j]=p[j]; a.sign[1][j]=1;
            for(int k=j+1;k<7;++k){
                int b=num[j][k];
                a.image[2][b]=a.image[3][b]=num[p[j]][p[k]];
                a.sign[2][b]=1;
                a.sign[3][b]=p[j]<p[k]?1:-1;
                a.odd^=(p[j]>p[k]);
            }
        }
        edges.at(a.odd).push_back(a);
    }while(std::next_permutation(p.begin(),p.end()));
    assert(edges[0].size()==2520&&edges[1].size()==2520);
    mpz_class total=0,value=0;
    long long count=0;
    for(int r=0;r<120;++r){
        std::vector<Term> terms;
        for(const auto& m:modes)for(int j=0;j<m.marks;++j){
            int u=std::abs(m.to[r][j])-1;
            int weight=m.to[r][j]<0 ? -m.weight : m.weight;
            assert(0<=u&&u<m.marks);
            Term term{m.edge,m.code[j],m.width,{}};
            for(int i=0;i<m.width;++i)for(int k=0;k<m.width;++k){
                Pair a=m.v[j*m.width+i], b=m.v[u*m.width+k];
                term.table.push_back({weight*dot(a,b),weight*dot(spin(a),b),
                                      weight*dot(spin(spin(a)),b)});
            }
            terms.push_back(std::move(term));
        }
        std::vector<Triple> co(nc);
        for(const auto& e:edges.at(par[r])){
            std::fill(co.begin(),co.end(),Triple{});
            co[0].fill(Z(1)<<101);
            for(const auto& t:terms){
                auto& v=co[t.code];
                for(int i=0;i<t.width;++i){
                    const auto& w=t.table[i*t.width+e.image[t.edge][i]];
                    if(e.sign[t.edge][i]>0)for(int a=0;a<3;++a)v[a]+=w[a];
                    else for(int a=0;a<3;++a)v[a]-=w[a];
                }
            }
            // Evaluate every actual zero-sum twist tuple, without using
            // orthogonality of the characters or a Fourier algorithm.
            for(int t=0;t<243;++t){
                Z a=0;
                for(int j=0;j<nc;++j)a+=co[j][phi[t*nc+j]];
                assert(-mass<=a&&a<=mass);
                U mag=U(a<0?-a:a);
                mpz_import(value.get_mpz_t(),1,1,sizeof mag,0,0,&mag);
                mpz_addmul(total.get_mpz_t(),value.get_mpz_t(),value.get_mpz_t());
                ++count;
            }
        }
    }
    assert(count==73483200);
    std::cout<<count<<" "<<total<<std::endl;
}
