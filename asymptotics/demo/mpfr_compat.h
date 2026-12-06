#pragma once
#if __has_include(<mpfr.h>)
# include <mpfr.h>
#else
// Minimal MPFR 4.x declarations for 64-bit Debian runtime-only installations.
// Use the packaged mpfr.h whenever available.
static_assert(sizeof(long) == 8 && sizeof(mp_limb_t) == 8, "Install MPFR headers");
extern "C" {
  typedef struct { long prec; int sign; long exponent; mp_limb_t *limbs; } mpfr_t[1];
  void mpfr_init2(mpfr_t, long);
  void mpfr_clear(mpfr_t);
  int mpfr_const_pi(mpfr_t, int);
  int mpfr_mul_2ui(mpfr_t, const mpfr_t, unsigned long, int);
  int mpfr_get_z(mpz_ptr, const mpfr_t, int);
  const char *mpfr_get_version();
  int mpfr_set_ui(mpfr_t,unsigned long,int);
  int mpfr_set_z(mpfr_t,mpz_srcptr,int);
  int mpfr_set(mpfr_t,const mpfr_t,int);
  int mpfr_sub_z(mpfr_t,const mpfr_t,mpz_srcptr,int);
  int mpfr_div_ui(mpfr_t,const mpfr_t,unsigned long,int);
  int mpfr_div_2ui(mpfr_t,const mpfr_t,unsigned long,int);
  int mpfr_add_ui(mpfr_t,const mpfr_t,unsigned long,int);
  int mpfr_add(mpfr_t,const mpfr_t,const mpfr_t,int);
  int mpfr_sub(mpfr_t,const mpfr_t,const mpfr_t,int);
  int mpfr_mul_z(mpfr_t,const mpfr_t,mpz_srcptr,int);
  int mpfr_div(mpfr_t,const mpfr_t,const mpfr_t,int);
  int mpfr_mul(mpfr_t,const mpfr_t,const mpfr_t,int);
  int mpfr_sqrt(mpfr_t,const mpfr_t,int);
  int mpfr_log(mpfr_t,const mpfr_t,int);
  int mpfr_log10(mpfr_t,const mpfr_t,int);
  int mpfr_exp10(mpfr_t,const mpfr_t,int);
  void mpfr_nextabove(mpfr_t);
}
# define MPFR_RNDD 3
# define MPFR_RNDU 2
#endif
