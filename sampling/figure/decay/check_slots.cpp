// Reproduce the saved packet slots without search or pruning. The separate
// sticker check in readout.py verifies the actual solutions.
#include <random>
#include <iostream>
#include <fstream>
#include <sstream>
#include <string>
#include <stdexcept>
#include <cassert>
using namespace std;
struct Replay{
    mt19937_64 gen;
    explicit Replay(uint64_t seed):gen(seed){}
    int next(int k){
        uint64_t q=k;
        uint64_t z=gen();
        while(z<(uint64_t(-q)%q))z=gen();
        return z%q;
    }
    string prefix(int d){
        string w;int axis=-1;bool first=false;
        for(int i=0;i<d;i++){
            if(first&&next(16)<=4)first=false;
            else {
                if(axis<0)axis=next(3);
                else axis=(axis+1+next(2))%3;
                first=next(32)<=18;
            }
            w+=char(65+axis*6+(first?0:3)+next(3));
        }
        return w;
    }
};
int main(int argc,char**argv){
    if(argc!=3)return 1;
    ifstream a(argv[1]),b(argv[2]);
    assert(a&&b);
    string plan,res;
    size_t N=0,Q=0,hit=0;
    while(getline(a,plan)){
        if(!getline(b,res))throw runtime_error("short output");
        string id;uint64_t seed;int k,lo,hi;
        istringstream in(plan);
        if(!(in>>id>>seed>>k>>lo>>hi))throw runtime_error("short plan");
        assert(res.substr(0,22)==id+":*");
        size_t pos=res.find(':',22);int recorded=pos==string::npos?-1:stoi(res.substr(pos+1));
        Replay r(seed);
        int slot=0,t=19,count;
        while(in>>count){
            for(int i=0;i<count;i++,slot++){
                string p=r.prefix(t-k);
                if(slot==recorded){
                    size_t end=res.find(',',pos);
                    assert(end!=string::npos);
                    assert(res.substr(pos+1,end-pos-1)==to_string(slot)+"/"+p);
                    pos=res.find(':',end);recorded=pos==string::npos?-1:stoi(res.substr(pos+1));
                    hit++;
                }
            }
            t++;
        }
        assert(in.eof()&&pos==string::npos);
        N++;Q+=slot;
    }
    assert(!getline(b,res));cout<<N<<" rows, "<<Q<<" prefix draws, "<<hit<<" recorded slots\n";
}
