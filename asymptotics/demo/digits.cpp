// Leading digits and decimal length of a(11^4000000). Requires F-over-Z.hex.
#include <gmpxx.h>
#include "mpfr_compat.h"
#include <chrono>
#include <fstream>
#include <iostream>
#include <stdexcept>
using namespace std;
using Z = mpz_class;
using Clock = chrono::steady_clock;
static void check(bool ok){if(!ok) throw runtime_error("check failed");}
int main() {
    try {
        auto start=Clock::now();
        ifstream f("F-over-Z.hex");
        Z L,w; unsigned long p;
        check(bool(f>>p>>hex>>L>>dec>>w));
        Z N;mpz_ui_pow_ui(N.get_mpz_t(),11,2000000);
        const unsigned long s=mpz_sizeinbase(N.get_mpz_t(),2);
        check(s>=174 && p==4*s+128 && w>0 && ((w*N*N*N*N)<<80)<L);
        const unsigned long prec=s+256;
        mpfr_t pl,pu,dl,du,z,cor,err,frac;
        mpfr_init2(pl,prec);mpfr_init2(pu,prec);
        mpfr_init2(dl,prec);mpfr_init2(du,prec);mpfr_init2(z,prec);
        mpfr_init2(cor,320);mpfr_init2(err,320);mpfr_init2(frac,320);
        // Downward rounding followed by one outward ulp gives a bracket.
        mpfr_const_pi(pl,MPFR_RNDD);
        mpfr_set(pu,pl,MPFR_RNDU);mpfr_nextabove(pu);
        mpfr_set_ui(dl,10,MPFR_RNDD);mpfr_log(dl,dl,MPFR_RNDD);
        mpfr_set(du,dl,MPFR_RNDU);mpfr_nextabove(du);
        mpfr_set_ui(err,1,MPFR_RNDD);mpfr_div_2ui(err,err,200,MPFR_RNDD);
        Z powers[2],heads[2];
        for(int i=0;i<2;++i){
            const auto rnd=i?MPFR_RNDU:MPFR_RNDD;
            mpfr_set_ui(z,2,rnd);mpfr_div_ui(z,z,3,rnd);mpfr_sqrt(z,z,rnd);
            mpfr_mul(z,z,i?pu:pl,rnd);mpfr_div(z,z,i?dl:du,rnd);
            mpfr_mul_z(z,z,N.get_mpz_t(),rnd);
            Z y=L;if(i)y+=w;
            mpfr_set_z(cor,y.get_mpz_t(),rnd);
            mpfr_div_2ui(cor,cor,p,rnd);mpfr_log10(cor,cor,rnd);
            // From |F/a-1| < 1/n^2, |log10(a/F)| <= 2/n^2 < 2^-200.
            if(i)mpfr_add(cor,cor,err,rnd);
            else mpfr_sub(cor,cor,err,rnd);
            mpfr_add(z,z,cor,rnd);
            mpfr_get_z(powers[i].get_mpz_t(),z,MPFR_RNDD);
            mpfr_sub_z(frac,z,powers[i].get_mpz_t(),rnd);
            mpfr_add_ui(frac,frac,24,rnd);mpfr_exp10(frac,frac,rnd);
            mpfr_get_z(heads[i].get_mpz_t(),frac,MPFR_RNDD);
        }
        check(powers[0]==powers[1] && heads[0]==heads[1]);
        const string count=(Z(powers[0]+1)).get_str(10);
        ofstream out("digit-count.txt");out<<count<<"\n";out.close();check(bool(out));
        cout<<"n = 11^4000000\nMPFR precision: "<<prec<<" bits\n";
        cout<<"leading 25 digits of a(n): "<<heads[0]<<"\n";
        cout<<"decimal length D of a(n): "<<count.substr(0,25)<<"..."<<count.substr(count.size()-25)<<"\n";
        cout<<"D has "<<count.size()<<" decimal digits, written in full to digit-count.txt\n";
        cout<<"elapsed seconds: "<<chrono::duration<double>(Clock::now()-start).count()<<"\n";
        mpfr_clear(pl);mpfr_clear(pu);mpfr_clear(dl);mpfr_clear(du);mpfr_clear(z);
        mpfr_clear(cor);mpfr_clear(err);mpfr_clear(frac);
    } catch(const exception& e){cerr<<e.what()<<"\n";return 1;}
}
