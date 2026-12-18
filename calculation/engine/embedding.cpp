// Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project, University of Washington and SLAC National Accelerator Laboratory. All rights reserved.
// Only the central response is needed. Eliminate the environment before
// applying the absorber t-matrix. Column-major complex64, LP64 LAPACK.
#include <algorithm>
#include <complex>
#include <vector>
#include <cmath>
using C = std::complex<float>;
extern "C" void cgesv_(int*,int*,C*,int*,int*,C*,int*,int*);
extern "C" void cgemm_(const char*,const char*,int*,int*,int*,const C*,const C*,int*,const C*,int*,const C*,C*,int*);

extern "C" void ofp_schur_(int *n_,int *p_,int *ld_,int *ts_,int *out_ld_,
        const C *g,const C *t,C *m,C *out,int *info) {
    int p=*p_, q=*n_-p, ld=*ld_, lo=*out_ld_;
    *info=-1;
    if(q<1 || p<1 || ld<*n_ || lo<p || *ts_<1) return;
    std::vector<C> y(q*p),s(p*p);
    std::vector<int> pivot(*n_);
    for(int j=0;j<p;j++) {
        std::copy_n(g+j*ld,p,out+j*lo);
        std::copy_n(g+j*ld+p,q,y.data()+j*q);
    }
    // D Y = G_ba. B = -G_ab T_b. Work in caller's D storage.
    cgesv_(&q,&p,m+p*(ld+1),&ld,pivot.data(),y.data(),&q,info);
    if(*info) return;
    const C minus(-1),plus(1);
    cgemm_("N","N",&p,&p,&q,&minus,m+p*ld,&ld,y.data(),&q,&plus,out,&lo);
    // R = G_aa - B Y. Solve (I - R T_a) X = R.
    for(int j=0;j<p;j++)
        for(int i=0;i<p;i++)
            s[j*p+i]=C(i==j)-out[j*lo+i]*t[j*(*ts_)];
    cgesv_(&p,&p,s.data(),&p,pivot.data(),out,&lo,info);
    for(int j=0;j<p;j++) for(int i=0;i<p;i++)
        if(!std::isfinite(std::abs(out[j*lo+i]))) *info=-2;
}
