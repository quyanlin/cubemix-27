// Emit just the finite generator actions used in the two induction steps.
// No large Chebyshev vectors or eigenvalue calculations are allocated here.
#define main archived_transfer_main
#include "../src/gap/transfer.cpp"
#undef main
#define main archived_bundle_main
#include "../src/gap/bundle.cpp"
#undef main
static void binary(int x){cout.write(reinterpret_cast<const char*>(&x),sizeof(x));}
template<class Rows>static void table(const Rows& rows){
    binary(int(rows.size()));
    for(auto& row:rows)for(auto x:row)binary(int(x));
}
int main(){
    static_assert(sizeof(int)==4);
    ios::sync_with_stdio(false);
    init_cube();
    for(auto& g:rb::move){
        for(auto i:g.c)binary(i);
        for(auto i:g.e)binary(i);
    }
    auto small=read_modes("results/modes.dat");
    for(int j=0;j<=6;++j){
        Transfer a(j?&small[j-1]:nullptr);
        binary(j);
        table(a.cs);table(a.cm);table(a.phase);table(a.em);
        table(a.ct);
        binary(int(a.cPhase.size()));
        for(int x:a.cPhase)binary(x);
    }
    auto large=waves("results/gap/modes.dat");
    for(int j=7;j<=12;++j)for(int beta=0;beta<9;++beta){
        Bundle q(large[j-1],beta);
        binary(j);binary(beta);
        table(q.ct);table(q.phase);table(q.ep);
    }
    assert(cout.good());
    return 0;
}
