// Matrix-free real-space dipole projection. Dirichlet walls, atomic units, C ABI.
#include <algorithm>
#include <cmath>
#include <numeric>
#include <vector>
using Vec = std::vector<double>;
static double dot(const Vec& u, const Vec& v) {
    return std::inner_product(u.begin(),u.end(),v.begin(),0.);
}
// alpha[0..m-1], beta[0..m-1] where beta[m-1] is the terminal residual norm.
extern "C" int ofp_krylov(int n, double h, const double* potential, const double* b,
                           int steps, double* alpha, double* beta) {
    if(n<2 || n>256 || !(h>0) || steps<1 || !potential || !b || !alpha || !beta) return -1;
    int s=n*n, len=n*s;
    Vec q(b,b+len), prev(len), v(len);
    double norm=std::sqrt(dot(q,q));
    if(!(norm>0 && std::isfinite(norm))) return -2;
    for(double& x:q) x/=norm;
    const double c=.5/(h*h);
    for(int t=0;t<steps;++t) {
        const double back=t?beta[t-1]:0.;
        int i=0;
        for(int z=0;z<n;++z) for(int y=0;y<n;++y) for(int x=0;x<n;++x,++i) {
            double near=(x?q[i-1]:0.)+(x+1<n?q[i+1]:0.)+
                        (y?q[i-n]:0.)+(y+1<n?q[i+n]:0.)+
                        (z?q[i-s]:0.)+(z+1<n?q[i+s]:0.);
            v[i]=(6*c+potential[i])*q[i]-c*near-back*prev[i];
        }
        alpha[t]=dot(q,v);
        for(int j=0;j<len;++j) v[j]-=alpha[t]*q[j];
        beta[t]=std::sqrt(dot(v,v));
        if(!std::isfinite(beta[t])) return -3;
        if(beta[t]<1.e-13) return t+1;
        prev.swap(q);
        for(int j=0;j<len;++j) q[j]=v[j]/beta[t];
    }
    return steps;
}
