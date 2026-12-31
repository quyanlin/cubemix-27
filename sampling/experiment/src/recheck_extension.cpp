// Independent streaming check of the 26/27 comparison. No project headers.
// Uses 54 sticker addresses (including six fixed centres), preimages under
// inverse words, a backward heat recurrence, and rational GMP arithmetic.
// Input: the archived text files only. No search table or numerical package.
// Precision extension: d and lNN are lower-only. uNN reuses an ordered
// slice of d for the upper observation only. No scoring formula changes.
// We also output exact raw moments to recompute means and standard errors.
#include <gmpxx.h>
#include <optional>
#include <algorithm>
#include <array>
#include <bit>
#include <cstdint>
#include <filesystem>
#include <fstream>
#include <iostream>
#include <limits>
#include <numeric>
#include <set>
#include <sstream>
#include <stdexcept>
#include <string>
#include <vector>
using std::array;
using std::string;
using std::vector;
using std::cout;
using Z=mpz_class;
using Q=mpq_class;

void need(bool valid,const string &message) {
    if(!valid) throw std::runtime_error(message);
}
Q fraction(Z a,const Z &b) {
    need(b>0,"denominator");
    Q r(a,b);r.canonicalize();return r;
}
Z floorq(const Q &x) {
    Z y;
    mpz_fdiv_q(y.get_mpz_t(),x.get_num_mpz_t(),x.get_den_mpz_t());
    return y;
}
long divdown(long x,long y) {return x/y-(x%y<0);}
Z power(const Z& x,int e) {
    Z y;mpz_pow_ui(y.get_mpz_t(),x.get_mpz_t(),e);return y;
}
vector<string> split(const string &s,char sep) {
    vector<string> t;
    size_t a=0,b;
    while((b=s.find(sep,a))!=string::npos) {
        t.push_back(s.substr(a,b-a));a=b+1;
    }
    t.push_back(s.substr(a));return t;
}
class File {
    string name;
    std::ifstream f;
public:
    explicit File(string s):name(s),f(s) {need(bool(f),"opening "+s);}
    bool more() {return f.peek()!=EOF;}
    string next() {
        string row;
        need(bool(std::getline(f,row))&&!f.eof(),"missing or partial row in "+name);
        return row;
    }
    void done() {need(!more()&&f.eof()&&!f.bad(),"trailing or unread data in "+name);}
};

// A physical sticker has an outward face and a position with the two
// remaining coordinates in {-1,0,1}. Maps go from source to destination.
namespace physical {
using Point=array<int,3>;
using Map=array<unsigned char,54>;
Map id;
array<Map,18> inverse;
array<array<int,24>,2> slot;
array<int,54> index;
int address(int face,Point x) {
    int j=face/2;
    need(x[j]==1-2*(face%2),"sticker normal");
    return 9*face+3*(x[(j+1)%3]+1)+x[(j+2)%3]+1;
}
Map compose(const Map& a,const Map& b) {
    Map r;
    for(int i=0;i<54;++i)r[i]=b[a[i]];
    return r;
}
void init() {
    std::iota(id.begin(),id.end(),0);
    for(int f=0;f<6;++f) {
        // Inverse of the clockwise quarter turn as seen from outside.
        int ax=f/2,sg=1-2*(f%2),b=(ax+1)%3,c=(ax+2)%3;
        auto rotate=[&](Point x) {
            int temp=x[b];x[b]=-sg*x[c];x[c]=sg*temp;return x;
        };
        Map m=id;
        for(int face=0;face<6;++face)for(int j=0;j<9;++j) {
            int a=face/2;
            Point n{};n[a]=1-2*(face%2);
            Point x=n;x[(a+1)%3]=j/3-1;x[(a+2)%3]=j%3-1;
            if(x[ax]!=sg)continue;
            Point nr=rotate(n);
            for(int i=0;i<3;++i)if(nr[i])
                m[address(face,x)]=address(2*i+(nr[i]<0),rotate(x));
        }
        inverse[3*f]=m;
        inverse[3*f+1]=compose(m,m);
        inverse[3*f+2]=compose(m,inverse[3*f+1]);
        need(compose(m,inverse[3*f+2])==id && inverse[3*f+1]!=id,"quarter turn");
    }
    // Number the pieces by their Cartesian signs. The corner sticker order
    // starts with the x normal and keeps the same handedness at every slot.
    index.fill(-1);
    for(int x:{-1,1})for(int y:{-1,1})for(int z:{-1,1}) {
        Point v{x,y,z};bool neg=x*y*z<0;
        int i=(x<0)+2*(y<0)+4*neg;
        for(int k=0;k<3;++k) {
            int a=neg?(3-k)%3:k;
            slot[0][3*i+k]=address(2*a+(v[a]<0),v);
        }
    }
    for(int a=0;a<3;++a)for(int b:{-1,1})for(int c:{-1,1}) {
        int j=(a+1)%3,k=(a+2)%3;
        Point v{};v[j]=b;v[k]=c;
        int i=a*4+(b<0)+2*(c<0);
        slot[1][2*i]=address(2*j+(b<0),v);
        slot[1][2*i+1]=address(2*k+(c<0),v);
    }
    for(auto &block:slot)for(int j=0;j<24;++j) {
        int pos=block[j];need(index[pos]<0 && pos%9!=4,"address conflict");
        index[pos]=j;
    }
}
Map decode(const string &s) {
    need(s.size()==20,"cube code");
    Map a=id;
    int parity=0;
    for(int block=0;block<=1;++block) {
        int off=8*block,n=8+4*block,radix=8<<block,m=3-block;
        int orientation=0,mask=0;
        for(int i=0;i<n;++i) {
            int code=s[off+i]-'A';
            need(code>=0,"piece code");
            int j=code%radix,r=code/radix;
            need(j<n && r<m && !(mask&(1<<j)),"piece permutation");
            parity+=std::popcount(unsigned(mask>>(j+1)));
            mask|=1<<j;orientation+=r;
            for(int u=0;u<m;++u)
                a[slot[block][m*j+u]]=slot[block][m*i+(u+r)%m];
        }
        need(orientation%m==0,"twists or flips");
    }
    need(parity%2==0,"parity");
    return a;
}
Map fromSolution(const string& w) {
    Map s=id;
    for(auto it=w.rbegin();it!=w.rend();++it) {
        unsigned code=*it-'A';
        if(code>=18)throw std::runtime_error("turn");
        s=compose(s,inverse[code]);
    }
    return s;
}
} // namespace physical
using physical::Map;

struct Type {int len,b;};
Type normal(const string &w) {
    int prev=-1,b=0;
    for(char c:w) {
        int x=c-'A';
        if(x<0||x>=18)throw std::runtime_error("turn");
        if(prev>=0 && x/6==prev/6) {
            need(prev%6<3 && x%6>=3,"word not reduced");++b;
        }
        prev=x;
    }
    return {int(w.size()),b};
}
Type reduce(const string &w) {
    // Repeatedly combine *whole* maximal runs on an axis. Empty runs
    // can expose new neighbours, so repeat until nothing changes.
    string s=w;
    for(;;) {
        string t;
        for(int p=0;p<int(s.size());) {
            int axis=(s[p]-'A')/6;
            int sums[2]={};
            while(p<int(s.size()) && (s[p]-'A')/6==axis) {
                int a=s[p++]-'A';sums[a/3%2]+=a%3+1;
            }
            for(int i=0;i<2;++i)if(sums[i]%4)
                t+=char('A'+6*axis+3*i+sums[i]%4-1);
        }
        if(t==s) {
            need(physical::fromSolution(t)==physical::fromSolution(w),"word reduction");
            return normal(s);
        }
        s=t;
    }
}

namespace law {
constexpr int last=27;
Z size("43252003274489856000");
Z raw[28],count[28][30][16],num[28][30][16],ways[28][3];
Q mean;
Z multiplicity(int l,int b) {
    if(!l)return 1;
    int n=l-b;
    Z comb=1;
    for(int j=1;j<=b;++j)comb=comb*(n-j+1)/j;
    return 3*power(2,n-1)*comb*power(6,l-2*b)*power(9,b);
}
int predictor(Type t) {
    const int x[]={53,65,81,95};
    const int y[]={46,36,31,28,26,25,24,23,22};
    if(t.len<17)return 100;
    if(t.len==17)return x[std::min(t.b,3)];
    return y[t.len-18];
}
void init() {
    raw[0]=1;count[0][0][0]=1;
    for(int n=1;n<=last;++n) {
        raw[n]=raw[n-1]*18;
        auto &p=count[n-1];
        count[n][0][0]=18*p[1][0];
        Z total=count[n][0][0];
        for(int l=1;l<=n;++l)for(int b=0;2*b<=l;++b) {
            // Count incoming last turns, ending in a single or double.
            Z &v=count[n][l][b];
            if(l>2*b)
                v=p[l-1][b]+2*p[l][b]+3*p[l+1][b+1]+12*p[l+1][b];
            if(b>0) {
                Z w=2*p[l-1][b-1]+4*p[l][b]+12*p[l+1][b];
                if(l>2*b)need(w==v,"last-syllable agreement");
                v=w;
            }
            total+=multiplicity(l,b)*v;
        }
        need(total==raw[n],"heat kernel normalization");
    }
    for(int n:{26,27})for(int l=0;l<=28;++l)for(int b=0;2*b<=l;++b) {
        num[n][l][b]=size*count[n][l][b];
        if(n==26&&l<=26)
            mean+=fraction(multiplicity(l,b)*predictor({l,b})*count[n][l][b],100*raw[n]);
    }
    // Weighted normal continuations given the previous half of a face
    // pair (0 or 1), or the empty prefix (2). Enumerate all next letters.
    for(auto& a:ways[0])a=1;
    for(int k=1;k<=last;++k)for(int state=0;state<3;++state) {
        for(int m=0;m<18;++m) {
            bool same=m<6&&state<2;
            if(same&&(state==1||m<3))continue;
            ways[k][state]+=(same?9:4)*ways[k-1][m/3%2];
        }
    }
}
Q inverseProbability(const string &u) {
    auto [l,b]=normal(u);
    if(l==1)return 18;
    need(2<=l&&l<=9,"prefix length");
    int lastface=(u.back()-'A')/3;
    return fraction(ways[l+18][2],power(4,l-b)*power(9,b)*ways[18][lastface%2]);
}
} // namespace law

long roots=0,prefixes=0,suffixes=0;
struct Root {
    string key;
    Map state;
    array<Z,2> shortMass{},longMass{};
    array<int,10> budget{};
    Q basic;
    int accepted=0,edge=0,shortCount=0,longCount=0;
    Root(const string& input,const string& row) {
        vector<string> cols=split(row,',');
        key=cols.front();need(key==input,"misaligned state");
        state=physical::decode(key);
        for(int i=0;i<12;++i) {
            int e=key[i+8]-'A';
            edge+=(e>=16?-1:1)*((e%16)/4==i/4?2:-1);
        }
        std::set<string> seen;
        for(size_t j=1;j<cols.size();++j) {
            string& w=cols[j];auto [l,b]=normal(w);
            need(l<=18 && seen.insert(w).second,"root word or duplicate");
            need(physical::fromSolution(w)==state,"root does not solve");
            ++roots;
            if(l<=16)accepted=1;
            ++(l==18?longCount:shortCount);
            for(int k=0;k<2;++k)
                (l==18?longMass:shortMass)[k]+=law::num[26+k][l][b];
        }
        if(1000*shortMass[0]+1350*longMass[0]>=
           (600-40*shortCount-30*longCount-7*edge)*law::raw[26])
            accepted=1;
        const Z &den=law::raw[27];
        Z r=shortMass[1]+longMass[1];
        if(r>=den)budget.fill(0);
        else if(5*r>=2*den||longCount>=14)budget={4,4,4,4,3,2,2,1,1,1};
        else if(4*r>=den||longCount>=10)budget={8,8,8,7,6,4,3,2,1,1};
        else budget={12,12,12,11,9,6,4,2,1,1};
        basic=fraction((460-20*shortCount-26*longCount-6*edge)*den
                       -650*shortMass[1]-800*longMass[1],1000*den);
        if(basic<0)basic=0;
        if(basic>Q(3,5))basic=Q(3,5);
    }
    Q mass(int k)const {return fraction(shortMass[k]+longMass[k],law::raw[26+k]);}
};

using Deficit=array<Q,2>;
Deficit packet(const Root &r,File &requests,File &lists) {
    vector<string> input=split(requests.next(),' ');
    vector<string> data=split(lists.next(),':');
    need(input[0]==r.key && data[0]==r.key && input.size()==data.size(),"packet key");
    Deficit d{1-r.mass(0),1-r.mass(1)};
    std::set<string> singles;
    size_t i=1;
    for(int k=1;k<=10;++k)for(int rep=0;rep<r.budget[k-1];++rep,++i) {
        need(i<input.size(),"missing prefix");++prefixes;
        const string &u=input[i];
        vector<string> col=split(data[i],',');
        need(u==col[0] && int(u.size())==k,"prefix mismatch");
        if(k==1)need(singles.insert(u).second,"sampling without replacement");
        normal(u);
        array<Z,2> sum{};
        std::set<string> seen;
        for(size_t j=1;j<col.size();++j) {
            string sol=u+col[j];auto [l,b]=normal(sol);
            need(l==18+k && seen.insert(col[j]).second,"suffix length or duplicate");
            need(physical::fromSolution(sol)==r.state,"prefix/suffix does not solve");
            ++suffixes;
            for(int m=0;m<2;++m)sum[m]+=law::num[26+m][l][b];
        }
        if(k<=9) {
            Q wt=law::inverseProbability(u)/r.budget[k-1];
            for(int m=0;m<2;++m)d[m]-=wt*fraction(sum[m],law::raw[26+m]);
        }
    }
    need(i==input.size(),"extra request");return d;
}

// Calculate the four matrix coefficients directly on each pair of stickers.
// All dot products here fit signed 64-bit integers by Cauchy-Schwarz and
// the input bounds checked in init(). No matrix diagonalization is used.
namespace controls {
static_assert(sizeof(long)>=8);
constexpr long scale=1L<<40;
struct Term {int block,weight;array<int,576> v;};
vector<Term> terms;
void init() {
    File f("results/focus/vectors.txt");
    Z bound=0;
    while(f.more()) {
        Term t;std::istringstream s(f.next());
        need(bool(s>>t.block>>t.weight)&&t.block>=0&&t.block<4&&t.weight>0,"vector");
        for(auto &v:t.v) {
            need(bool(s>>v),"coordinate");
            bound+=Z(t.weight)*v*v;
        }
        string extra;need(!(s>>extra),"long vector");terms.push_back(t);
    }
    f.done();need(bound*2000<Z(std::numeric_limits<long>::max())&&terms.size()==7,"bounds");
}
using Feature=array<long,4>;
Feature evaluate(const Map &s) {
    using namespace physical;
    int where[2][24];
    for(int b=0;b<2;++b)for(int i=0;i<24;++i)
        where[b][i]=physical::index[s[slot[b][i]]];
    Feature ans{};
    for(const auto &t:terms) {
        long v=0;
        for(int i=0;i<24;++i)for(int j=0;j<24;++j)
            v+=long(t.v[24*i+j])*t.v[24*where[0][i]+where[1][j]];
        ans[t.block]+=v*t.weight;
    }
    return ans;
}
long cheap(const Feature &f) {
    long v=1290*f[0]+674*f[1]+578*f[2]+486*f[3];
    return std::clamp(24300-divdown(v,scale),0L,75000L);
}
int predictor(const Root &r,const Feature &f) {
    long v=1100*f[0]+530*f[1]+450*f[2]+340*f[3];
    Q score=fraction(115000*r.shortMass[1]+108000*r.longMass[1],law::raw[27])
        +900*r.longCount+fraction(v,scale);
    Z h=38700-floorq(score);
    if(h<=0)return 0;
    if(h>=75000)return 75000;
    return h.get_si();
}
Q shift(const array<int,8>& h,const array<int,8>& cap,int j) {
    // Find all saturated coordinates at once and redistribute their excess.
    array<bool,8> fixed{};
    for(int pass=0;pass<8;++pass) {
        int sum=0,n=0;
        for(int i=0;i<8;++i) {
            if(fixed[i])sum-=cap[i];
            else {sum+=h[i];++n;}
        }
        need(n>0,"feasibility");
        Q water=fraction(sum,n),check=0,selected=0;
        bool change=false;
        for(int i=0;i<8;++i) {
            Q v=water-h[i];
            if(v>cap[i]) {
                if(!fixed[i])change=true;
                fixed[i]=true;v=cap[i];
            }
            if(i==j)selected=v;
            check+=v;
        }
        if(!change) {
            need(check==0,"index control");return selected/100000;
        }
    }
    throw std::runtime_error("water level");
}
Q center(long original,File &uniforms) {
    long diff=0;
    for(int g=0;g<4;++g) {
        long other=0;
        for(int i=0;i<8;++i)other+=cheap(evaluate(physical::decode(uniforms.next())));
        diff+=std::clamp(other-original,-80000L,80000L);
    }
    return fraction(diff,3200000);
}
} // namespace controls

Q positive(Q x) {return x<0?Q(0):x;}
struct Follow {
    File request,list,fresh;
    long repeated=0;
    explicit Follow(string s):request(s+".ext"),list(s+".values"),fresh(s+".cheap") {}
    Q observe(const vector<Root>& group,int j,const Deficit &initial) {
        const Root &r=group[j];
        array<int,8> h{},cap{};
        long first=0;
        for(int i=0;i<8;++i) {
            const Root &v=group[i];
            auto a=controls::evaluate(v.state);
            first+=controls::cheap(a);
            h[i]=controls::predictor(v,a);
            cap[i]=v.mass(1)>=1?104000:4000+int(floorq(100000*v.mass(1)).get_si());
        }
        int side=h[j]<8500?1:-1;
        bool trigger[2];
        for(int k=0;k<2;++k)trigger[k]=r.mass(k)<1 && side*initial[k]>0;
        Q z=positive(initial[1]);
        if(trigger[0]||trigger[1]) {
            ++repeated;
            Q pos=z,neg=positive(-initial[1]);int count=(side*initial[1]>0);
            for(int k=0;k<3;++k) {
                Q v=packet(r,request,list)[1];
                pos+=positive(v);neg+=positive(-v);count+=side*v>0;
            }
            if(trigger[1]) {
                need(count>=1,"trigger count");
                z-=std::min(pos,neg)/count;
            }
        }
        Q a=z+controls::shift(h,cap,j)+controls::center(first,fresh);
        need(a<=Q(57,50),"upper range");
        return a;
    }
    void done() {request.done();list.done();fresh.done();}
};

// Enclose the mathematical product mixture directly with dyadic intervals.
// Each signed increment /1000 is enclosed on a 160-bit binary grid.
// Endpoints of products are rounded outwards to 352 fractional bits.
// This differs from the decimal input grid of the primary Python replay.
class Test {
    string name;
    Q where;
    bool up;
    vector<int> grid;
    Z one=power(2,160),unit=power(2,352),den,peak=0;
    vector<Z> left,right;
    long number=0,at=0,first=0,initial=0;
    Z sum=0;
public:
    Test(string s,int tick,bool upper,vector<int> stakes,int scale=10000):
        name(s),where(fraction(tick,scale)),up(upper),grid(stakes),
        den(unit*int(stakes.size())),left(stakes.size(),unit),right(left) {}
    void add(const Q& obs) {
        ++number;
        sum+=floorq(obs*one);
        Q delta=(obs-where)*one/1000;if(up)delta=-delta;
        Z a=floorq(delta),b=-floorq(-delta);
        Z value=0;
        for(size_t i=0;i<grid.size();++i) {
            Z l=one+a*grid[i],r=one+b*grid[i];
            need(l>0 && r>=l,"test factor");
            left[i]=(left[i]*l)>>160;
            right[i]=(right[i]*r+one-1)>>160;
            value+=left[i];
        }
        if(value>peak) {peak=value;at=number;}
        if(!first&&value>=den*power(10,10))first=number;
        if(!initial&&value>=den*power(10,13))initial=number;
    }
    void report()const {
        if(!number)return;
        Z a=std::accumulate(left.begin(),left.end(),Z(0));
        Z b=std::accumulate(right.begin(),right.end(),Z(0));
        need(a<=b,"product bounds");
        cout.precision(12);
        cout<<name<<" n="<<number<<" mean~"<<fraction(sum,number*one).get_d()
            <<" t="<<where<<" floor(exact E) in ["<<a/den<<","<<b/den<<"]"
            <<" peak_floor_at_least="<<peak/den<<" at="<<at
            <<" first_1e10="<<first<<" first_1e13="<<initial<<"\n";
    }
    bool passes()const {return first!=0;}
    bool passes_initial()const {return initial!=0;}
};
const vector<int> low={4,8,12,16,20,24,28,32,40,50,60,75,100};
const vector<int> high={50,100,150,200,250,300,350,400,450,500,550,600,650,700,730};
const vector<int> extra={40,80,120,160,200,250,300,350,400,460,520,580,640,700,760,820,880,940,1000};
struct Checks {
    Test lower{"primary26",2500,false,low},plain{"basic27",2500,true,high},
        focused{"follow27",2500,true,extra};
    Test single{"single27",2500,true,{1000}};
    Test endpointL,endpointH;
    std::ofstream lo,hi;
    struct Moments {
        Q s=0,s2=0;
        size_t n=0;
        void record(const Q &x){ ++n;s+=x;s2+=x*x; }
        void report(const string &label)const {
            cout<<"MOMENTS "<<label<<" "<<n<<" "<<s<<" "<<s2<<"\n";
        }
    } momH,momV;
    const Z decimal=power(10,14);
    Checks(int a,int b,const string& scores,int scale):
          endpointL("lower26",a,false,low,scale),endpointH("upper27",b,true,extra,scale) {
        if(!scores.empty()) {
            need(std::filesystem::create_directories(scores),"choose a new scores directory");
            lo.exceptions(std::ios::badbit|std::ios::failbit);
            hi.exceptions(std::ios::badbit|std::ios::failbit);
            lo.open(scores+"/primary26.txt");hi.open(scores+"/upper27.txt");
        }
    }
    void read(const string& letter,bool basicOnly) {
        string s="results/confirm/"+letter;
        const bool lowerOnly=letter=="d" || letter[0]=='l', upperOnly=letter[0]=='u';
        File input(s+".in"),output(s+".out"),labels(s+".labels");
        std::optional<File> choices,request,answers;
        if (!lowerOnly) {
            choices.emplace(s+".choice"); request.emplace(s+".ext"); answers.emplace(s+".values");
        }
        bool repeat=letter!="a" && !basicOnly && !lowerOnly;
        vector<Follow> aux;
        if(repeat)aux.emplace_back("results/focus/"+letter);
        int n=0,x=0,y=0;
        while(labels.more()) {
            vector<Root> group;
            for(int i=0;i<8;++i) {
                string lab=labels.next();
                need(lab.size()==28&&lab[1]==' '&&(lab[0]=='0'||lab[0]=='1'),"label");
                string w=lab.substr(2);
                Root a(input.next(),output.next()),b(input.next(),output.next());
                if(lab[0]=='1')std::swap(a,b);
                need(physical::fromSolution(w)==a.state,"26-turn input");
                x+=a.accepted;y+=b.accepted;
                Q v=law::mean+a.accepted-b.accepted
                    +fraction(b.edge-law::predictor(reduce(w)),100);
                if(!upperOnly){
                    momH.record(v);lower.add(v);endpointL.add(v);
                    if(lo.is_open())lo<<floorq(decimal*v)<<'\n';
                }
                group.push_back(b);++n;
            }
            if(lowerOnly)continue;
            string choice=choices->next();
            need(choice.size()==1&&choice[0]>='0'&&choice[0]<='7',"chosen index");
            int j=choice[0]-'0';
            Deficit d=packet(group[j],*request,*answers);
            Q z=positive(d[1])-group[j].basic;
            for(const auto& v:group)z+=v.basic/8;
            need(z<=Q(61,40),"basic upper range");plain.add(z);
            if(repeat) {
                Q v=aux.front().observe(group,j,d);
                momV.record(v);focused.add(v);endpointH.add(v);single.add(v);
                if(hi.is_open())hi<<-floorq(-decimal*v)<<'\n';
            }
        }
        labels.done();input.done();output.done();
        if(!lowerOnly){choices->done();request->done();answers->done();}
        if(repeat)aux.front().done();
        cout<<"Batch "<<letter<<" pairs="<<n<<" accepted(X,Y)="<<x<<","<<y
            <<" base groups="<<(lowerOnly?0:n/8)<<" repeat groups="<<(repeat?aux.front().repeated:0)<<"\n";
        cout<<"Cumulative witnesses: short="<<roots<<" prefixes="<<prefixes
            <<" suffixes="<<suffixes<<"\n";
        lower.report();plain.report();focused.report();
        momH.report("primary26");momV.report("upper27");
        single.report();
        endpointL.report();endpointH.report();
        if(lo.is_open()) {lo.flush();hi.flush();}
        cout.flush();
    }
};

int main(int argc,char **argv) {
    try {
        int l=2500,h=2500,scale=10000;
        string scores;
        bool basicOnly=false,require=false;
        vector<string> batches;
        for(int i=1;i<argc;++i) {
            string a=argv[i];
            if(a=="--basic")basicOnly=true;
            else if(a=="--require")require=true;
            else if(a=="--scores"&&i+1<argc)scores=argv[++i];
            else if((a=="--bounds" || a=="--millionths") && i+2<argc) {
                scale=a=="--bounds" ? 10000 : 1000000;
                l=std::stoi(argv[++i]);h=std::stoi(argv[++i]);
            } else {
                bool ext=a.size()>=3 && (a[0]=='u'||a[0]=='l')
                            && a.find_first_not_of("0123456789",1)==string::npos;
                if(batches.size()<4)
                    need(a.size()==1&&a[0]=='a'+int(batches.size()),"start with a b c d");
                else {
                    need(ext,"only scheduled blocks lNN or uNN after d");
                    const int next=1+std::count_if(batches.begin(),batches.end(),
                        [&](const string &prior){return prior[0]==a[0];});
                    need(std::stoi(a.substr(1))==next,"wrong block order");
                }
                batches.push_back(a);
            }
        }
        need(!batches.empty()&&l>=22*(scale/100)&&l<=28*(scale/100)&&
             h>=18*(scale/100)&&h<=32*(scale/100),
             "Usage: work/recheck [--basic] [--require] [--bounds L H | --millionths L H] [--scores DIR] a [b ...]");
        physical::init();law::init();controls::init();
        Checks tests(l,h,scores,scale);
        for(const auto& b:batches)tests.read(b,basicOnly);
        bool pass=tests.lower.passes()&&tests.focused.passes();
        cout<<"Both 1/4 tests crossed 10^13: "<<(tests.lower.passes_initial()&&tests.focused.passes_initial()?"yes":"no")<<"\n";
        cout<<"Both 1/4 tests crossed 10^10: "<<(pass?"yes":"no")<<"\n";
        if(require)need(pass && tests.endpointL.passes() && tests.endpointH.passes(),
            "specified comparisons did not all cross 10^10");
        return 0;
    } catch(const std::exception& e) {
        std::cerr<<"Check failed: "<<e.what()<<"\n";return 1;
    }
}
