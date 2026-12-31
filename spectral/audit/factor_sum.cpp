// Add a list of positive rational rank-one terms, maintaining a common
// denominator. Check all entries directly against an integer matrix/scale.
// No elimination, estimated eigenvalues or rounding are used here.
#include <gmpxx.h>
#include <iostream>
#include <vector>
#include <cassert>
#include <algorithm>
using namespace std;
#ifdef NDEBUG
#error Assertions must be enabled.
#endif
int main(){
    int n,rank,scale;
    cin>>n>>rank>>scale;
    assert(cin&&n==336&&rank==288&&scale==250);
    vector<vector<mpz_class>> s(n,vector<mpz_class>(n));
    vector<vector<int>> a(n,vector<int>(n));
    for(int i=0;i<n;i++) for (int j=0;j<n;j++) {
        cin>>a[i][j];assert(cin);
        if(j<=i) assert(a[i][j]==a[j][i]);
    }
    mpz_class den=1;
    int prev=-1;
    for (int r=0;r<rank;r++){
        int pos;mpz_class p,q;
        cin>>pos>>p>>q;assert(cin && prev<pos&&pos<n&&p>0&&q>0);
        for(int i=prev+1;i<pos;i++) for(int j=i;j<n;j++) assert(scale*s[i][j]==den*a[i][j]);
        prev=pos;
        vector<mpz_class> z(n);
        for(int i=pos;i<n;i++) {cin>>z[i];assert(cin);}
        assert(z[pos]!=0);
        mpz_class h=gcd(den,q),grow=q/h,w=(den/h)*p;
        den*=grow;
        // Earlier rows have already been checked. Later columns have
        // leading zeros and can never modify those entries.
        mpz_class common=den;
        for(int i=pos;i<n;i++){
            mpz_class c=w*z[i];
            for(int j=i;j<n;j++){
                auto& x=s[i][j];
                x*=grow;
                mpz_addmul(x.get_mpz_t(),c.get_mpz_t(),z[j].get_mpz_t());
                if (common>1) mpz_gcd(common.get_mpz_t(),common.get_mpz_t(),x.get_mpz_t());
            }
        }
        // Common factors can be cancelled on the trailing square.
        if(common>1){
            den/=common;
            for(int i=pos;i<n;i++) for(int j=i;j<n;j++) {
                auto& x=s[i][j];
                mpz_divexact(x.get_mpz_t(),x.get_mpz_t(),common.get_mpz_t());
            }
        }
        for(int j=pos;j<n;j++) assert(scale*s[pos][j]==den*a[pos][j]);
    }
    string extra;
    assert(!(cin>>extra));
    for(int i=prev+1;i<n;i++) for(int j=i;j<n;j++) assert(scale*s[i][j]==den*a[i][j]);
    cout<<"Positive rank-one sum reconstructed all "<<n*n<<" rational matrix entries."<<endl;
}
