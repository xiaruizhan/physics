// Driven radial Dirac evolution. Two Gauss nodes per cell, fourth-order
// Magnus generator, [2/2] diagonal Pade map. The last component accumulates
// the dipole matrix element, with no stored continuum wave functions.
#include <cstddef>
#include <cmath>
#include <algorithm>

namespace {
struct Mat {
    double a,b,d,u,v;  // [a b 0; d -a 0; u v 0]
};
constexpr int block=64;
}

// cell layout: h, then (-kappa/r,-V/c,rG,rF) at each of the two radii.
// energy buffer is in Hartree, without rest energy. One row (P,Q,M) per energy.
extern "C" int xas_spinor_v1(const double* cells, std::size_t size, double c,
                            const double* energies, std::size_t n, double p0, double q0,
                            double* out, std::size_t nout) {
    if(!cells || !energies || !out || !size || size%9 || !n || nout%3 || nout/3!=n ||
       !(c>0) || !std::isfinite(c) || !std::isfinite(p0) || !std::isfinite(q0)) return 1;
    for(std::size_t i=0;i<size;++i)
        if(!std::isfinite(cells[i]) || (i%9==0 && !(cells[i]>0))) return 2;
    for(std::size_t i=0;i<n;++i)
        if(!std::isfinite(energies[i]) || !(energies[i]>0)) return 3;
    for(std::size_t start=0;start<n;start+=block){
        const int m=static_cast<int>(std::min<std::size_t>(block,n-start));
        double p[block],q[block],acc[block],w[block];
        for(int i=0;i<m;++i) {
            p[i]=p0; q[i]=q0; acc[i]=0.; w[i]=energies[start+i]/c;
        }
        for(std::size_t j=0;j<size;j+=9){
            const double *s=cells+j;
            const double h=s[0], g=h/2, t=-0.14433756729740644113*h*h;
            for(int i=0;i<m;++i){
                const double l=s[2]+w[i],r=s[6]+w[i];
                const Mat A{s[1],2*c+l,-l,s[3],s[4]};
                const Mat B{s[5],2*c+r,-r,s[7],s[8]};
                const double a=g*(A.a+B.a)+t*(A.b*B.d-B.b*A.d);
                const double b=g*(A.b+B.b)+2*t*(A.a*B.b-B.a*A.b);
                const double d=g*(A.d+B.d)+2*t*(B.a*A.d-A.a*B.d);
                const double u=g*(A.u+B.u)+t*(A.u*B.a+A.v*B.d-B.u*A.a-B.v*A.d);
                const double v=g*(A.v+B.v)+t*(A.u*B.b-A.v*B.a-B.u*A.b+B.v*A.a);
                // G^2 = (a^2+bd)I on the two spinor components. Since
                // the third column vanishes, only a 2x2 inverse is needed.
                const double s2=a*a+b*d, k=1.+s2/12., inv=1./(k*k-.25*s2);
                const double x=((k+.5*a)*p[i]+.5*b*q[i])*inv;
                const double y=((k-.5*a)*q[i]+.5*d*p[i])*inv;
                p[i]+=a*x+b*y;
                q[i]+=d*x-a*y;
                acc[i]+=u*x+v*y;
            }
        }
        for(int i=0;i<m;++i) {
            if(!std::isfinite(p[i])||!std::isfinite(q[i])||!std::isfinite(acc[i])) return 4;
            auto y=out+3*(start+i);
            y[0]=p[i];y[1]=q[i];y[2]=acc[i];
        }
    }
    return 0;
}
