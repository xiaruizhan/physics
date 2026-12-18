// Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project,
// University of Washington and SLAC National Accelerator Laboratory. All rights reserved.
// Damped type-II Anderson acceleration on r^3-weighted valence density. Sequential ABI.
#include <algorithm>
#include <cmath>
#include <numeric>
#include <vector>
using V=std::vector<double>;
static double dot(const V& x, const V& y) {
    return std::inner_product(x.begin(),x.end(),y.begin(),0.);
}
extern "C" void ofp_mix_(int* iter, double* beta, int* nph, const int* last,
                          const double* wt, const double* old, const double* residual,
                          double* out, int* info, double* norm) {
    constexpr int depth=5;
    static thread_local std::vector<V> xs,fs;
    std::vector<int> ix;
    V x,f;
    for(int p=0;p<=*nph;++p) for(int i=0;i<last[p];++i) {
        int j=251*p+i;
        ix.push_back(j);
        x.push_back(old[j]*wt[i]);
        f.push_back(residual[j]);
    }
    if(*iter==1 || (!xs.empty() && x.size()!=xs.back().size())) { xs.clear(); fs.clear(); }
    xs.push_back(x); fs.push_back(f);
    if(xs.size()>depth+1) { xs.erase(xs.begin()); fs.erase(fs.begin()); }
    const int m=int(xs.size())-1;
    const auto n=x.size();
    std::vector<V> df(m,V(n));
    double a[depth][depth+1]{}, trace=0.;
    for(int i=0;i<m;++i) {
        for(size_t j=0;j<n;++j) df[i][j]=fs[i+1][j]-fs[i][j];
        for(int k=0;k<=i;++k) a[k][i]=a[i][k]=dot(df[i],df[k]);
        a[i][m]=dot(df[i],f);
        trace+=a[i][i];
    }
    for(int i=0;i<m;++i) a[i][i]+=std::max(1e-30,trace*1e-8);
    for(int i=0;i<m;++i) {
        int p=i;
        for(int k=i+1;k<m;++k) if(std::abs(a[k][i])>std::abs(a[p][i])) p=k;
        for(int k=i;k<=m;++k) std::swap(a[i][k],a[p][k]);
        for(int k=m;k>=i;--k) a[i][k]/=a[i][i];
        for(int k=0;k<m;++k) if(i!=k)
            for(int j=m;j>=i;--j) a[k][j]-=a[k][i]*a[i][j];
    }
    V step(n);
    for(size_t j=0;j<n;++j) {
        step[j]=*beta*f[j];
        for(int i=0;i<m;++i)
            step[j]-=a[i][m]*(xs[i+1][j]-xs[i][j]+*beta*df[i][j]);
    }
    *norm=std::sqrt(dot(f,f));
    *info=std::sqrt(dot(step,step))<=4*std::abs(*beta)*(*norm)?m:-1;
    for(size_t j=0;j<n;++j)
        out[ix[j]]=(x[j]+(*info<0?*beta*f[j]:step[j]))/wt[ix[j]%251];
}
