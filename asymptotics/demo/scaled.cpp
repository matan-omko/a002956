// Directed enclosure of F(n) / exp(pi sqrt(2n/3)) for n = 11^(2k).
// Requires GMP and MPFR. See README.md for the Taylor polynomial and its tail.
#include <gmpxx.h>
#include "mpfr_compat.h"
#include <chrono>
#include <cstdio>
#include <cstdlib>
#include <iostream>
#include <stdexcept>
#include <string>
using Z = mpz_class;
using Clock = std::chrono::steady_clock;
using namespace std;
static unsigned long p;
static Z B;
static void check(bool ok) { if (!ok) throw runtime_error("check failed"); }
static Z ceildiv(const Z &a, const Z &b) {
    Z t; mpz_cdiv_q(t.get_mpz_t(),a.get_mpz_t(),b.get_mpz_t()); return t;
}
static Z upshift(const Z &a) {
    Z t; mpz_cdiv_q_2exp(t.get_mpz_t(),a.get_mpz_t(),p); return t;
}
struct I { Z lo,hi; }; // Represents [lo/B, hi/B].
static I mul(const I &a,const I &b) {
    check(a.lo>=0 && b.lo>=0);
    return {(a.lo*b.lo)>>p,upshift(a.hi*b.hi)};
}
static void add(I &a,const I &b,long u,unsigned long v) {
    // GMP C++ division truncates. Use floor and ceiling explicitly for signed values.
    Z x=(u>=0 ? b.lo:b.hi)*u, y=(u>=0 ? b.hi:b.lo)*u;
    mpz_fdiv_q_ui(x.get_mpz_t(),x.get_mpz_t(),v);
    mpz_cdiv_q_ui(y.get_mpz_t(),y.get_mpz_t(),v);
    a.lo+=x; a.hi+=y;
}
static I evaluate(const Z &N,unsigned long s) {
    // pi0 <= pi * 2^r <= pi0+1 by downward rounding.
    const unsigned long r=3*s+160;
    mpfr_t x; mpfr_init2(x,r+16);
    mpfr_const_pi(x, MPFR_RNDD);
    check(mpfr_mul_2ui(x,x,r,MPFR_RNDD)==0);
    Z pi0; mpfr_get_z(pi0.get_mpz_t(),x,MPFR_RNDD); mpfr_clear(x);
    Z c0=sqrt((2*pi0*pi0)/3);
    // c0 <= c*2^r < c0+2 since sqrt(2/3) < 1.
    const Z a=c0<<(p-r);
    const Z unit=Z(1)<<(p-r);
    const I z={a/N,ceildiv(a+2*unit,N)};            // c/N
    const Z b=Z(1)<<(p+r);
    const Z den=N*c0;
    const I v={b/(den+2*N),ceildiv(b,den)};         // 1/(c*N)
    const Z N2=N*N;
    const I w={B/N2,ceildiv(B,N2)};                 // 1/N^2
    I poly={B,B};
    const I zz=mul(z,z);
    add(poly,z,23,48); add(poly,v,-1,1);
    add(poly,zz,10897,4608); add(poly,w,-23,16);
    add(poly,mul(zz,z),6367751,663552);
    add(poly,mul(z,w),-10897,768); add(poly,mul(v,w),23,16);
    add(poly,mul(zz,zz),4810098721L,127401984);
    add(poly,mul(zz,w),-31838755,331776); add(poly,mul(w,w),54485,1536);
    check(s>=174);
    --poly.lo; ++poly.hi;                           // Cauchy tail < 1/B.
    const Z t=sqrt(Z(3)<<(2*p));
    const I amplitude={(5*t)/66,ceildiv(5*(t+1),66)};
    return mul(amplitude,poly);
}
int main(int argc,char **argv) {
    try {
        const auto start=Clock::now();
        const unsigned long k=argc>1 ? stoul(argv[1]) : 2000000;
        check(k>=51 && k<=100000000);
        const string path=argc>2 ? argv[2] : "F-over-Z.hex";
        Z N; mpz_ui_pow_ui(N.get_mpz_t(),11,k);
        const unsigned long s=mpz_sizeinbase(N.get_mpz_t(),2);
        p=4*s+128; B=Z(1)<<p;
        const I y=evaluate(N,s);
        check(y.lo>0 && y.lo<y.hi);
        const Z width=y.hi-y.lo;
        check(((width*N*N*N*N)<<80) < y.lo);
        FILE *f=fopen(path.c_str(),"w"); check(f);
        check(gmp_fprintf(f,"%lu\n%Zx\n%Zd\n",p,y.lo.get_mpz_t(),width.get_mpz_t())>0);
        check(fclose(f)==0);
        const unsigned long digits=48; const Z T=Z(1)<<(4*digits);
        const Z head=(y.lo*T)>>p; check(head==((y.hi*T)>>p));
        cout<<"n = 11^"<<2*k<<"\nGMP "<<gmp_version<<", MPFR "<<mpfr_get_version()<<"\n";
        cout<<"fractional bits: "<<p<<"\ninterval width: "<<width<<" * 2^-"<<p
            <<"\nrelative width < 2^-80 / n^2\nF(n)/Z(n) starts 0x0."<<head.get_str(16)<<"...\n";
        cout<<"endpoint file: "<<path<<"\nelapsed seconds: "
            <<chrono::duration<double>(Clock::now()-start).count()<<"\n";
    } catch (const exception &e) { cerr<<e.what()<<"\n";return 1; }
}
