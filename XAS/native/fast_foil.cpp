// Two independent hot loops of the spherical Dirac calculation.
// Double precision. There are no material tables or experimental inputs.
#include <algorithm>
#include <cmath>
#include <cstddef>

namespace {
// Pivoted tridiagonal elimination. Diagonal symmetry is lost after a row
// interchange. Store the extra superdiagonal explicitly in that case.
bool eliminate(std::size_t n, double* d, double* upper, double* lower, double* rhs) {
    for (std::size_t i=0; i+1<n; ++i) {
        if (std::abs(d[i])>=std::abs(lower[i])) {
            if (d[i]==0.) return false;
            double f=lower[i]/d[i];
            d[i+1]-=f*upper[i];
            rhs[i+1]-=f*rhs[i];
            lower[i]=0.;
        } else {
            double f=d[i]/lower[i];
            d[i]=lower[i];
            double b=d[i+1];
            d[i+1]=upper[i]-f*b;
            upper[i]=b;
            lower[i]=0.;
            if (i+2<n) {
                lower[i]=upper[i+1];
                upper[i+1]*=-f;
            }
            double r=rhs[i+1];
            rhs[i+1]=rhs[i]-f*r;
            rhs[i]=r;
        }
    }
    if (d[n-1]==0.) return false;
    rhs[n-1]/=d[n-1];
    rhs[n-2]=(rhs[n-2]-upper[n-2]*rhs[n-1])/d[n-2];
    for (std::size_t i=n-2; i-- > 0;) {
        rhs[i]=(rhs[i]-upper[i]*rhs[i+1]-lower[i]*rhs[i+2])/d[i];
    }
    return true;
}
}

// vu,lo,hi,p each length n. vf,q length n+1. Scratch 6*(n+1).
// The Schur complement eliminates the staggered small component, then
// recovers it to normalize the entire spinor. Each call owns a fresh seed.
extern "C" int fast_bound(std::size_t n, const double* vu, const double* vf,
           const double* lo, const double* hi, double* p, double* q, double* energy,
           double* scratch, std::size_t nwork) {
    if (n<2 || nwork/6<n+1 || !vu || !vf || !lo || !hi || !p || !q || !energy || !scratch)
        return 1;
    double* inv=scratch;
    double* d=inv+n+1;
    double* upper=d+n+1;
    double* lower=upper+n+1;
    double* u=lower+n+1;
    double* v=u+n+1;
    double change=1.;
    for (int pass=0; pass<12; ++pass) {
        double shift=*energy-1.e-7*std::max(1.,std::abs(*energy));
        for (std::size_t j=0; j<=n; ++j) inv[j]=1./(shift-vf[j]);
        for (std::size_t i=0; i<n; ++i) {
            d[i]=(vu[i]-shift)+lo[i]*lo[i]*inv[i+1]+hi[i]*hi[i]*inv[i];
            u[i]=p[i]+lo[i]*(inv[i+1]*q[i+1])+hi[i]*(inv[i]*q[i]);
        }
        for (std::size_t i=0; i+1<n; ++i)
            upper[i]=lower[i]=lo[i]*hi[i+1]*inv[i+1];
        if (!eliminate(n,d,upper,lower,u)) return 2;
        v[0]=(hi[0]*u[0]-q[0])*inv[0];
        v[n]=(lo[n-1]*u[n-1]-q[n])*inv[n];
        for (std::size_t i=1; i<n; ++i)
            v[i]=(lo[i-1]*u[i-1]+hi[i]*u[i]-q[i])*inv[i];
        double uu=0., vv=0., ov=0.;
        for (std::size_t i=0; i<n; ++i) {
            uu+=u[i]*u[i]; vv+=v[i]*v[i]; ov+=u[i]*p[i];
        }
        double norm=std::sqrt(uu+(vv+v[n]*v[n]));
        if (!(norm>0.) || !std::isfinite(norm)) return 3;
        if (ov<0.) norm=-norm;
        double dp=0., dq=0.;
        for (std::size_t i=0; i<n; ++i) {
            u[i]/=norm;
            double x=p[i]-u[i];
            dp+=x*x;
            p[i]=u[i];
        }
        for (std::size_t i=0; i<=n; ++i) {
            v[i]/=norm;
            double y=q[i]-v[i];
            dq+=y*y;
            q[i]=v[i];
        }
        double large=0., small=0., cross=0.;
        for (std::size_t i=0; i<n; ++i) {
            large+=p[i]*p[i]*vu[i];
            small+=q[i]*q[i]*vf[i];
            cross+=p[i]*(lo[i]*q[i+1]+hi[i]*q[i]);
        }
        *energy=large+(small+q[n]*q[n]*vf[n])+2.*cross;
        change=std::sqrt(dp+dq);
        if (change<2.e-10) break;
    }
    if (!(change<=1.e-7) || !std::isfinite(*energy)) return 4;
    return 0;
}

// Two Gauss nodes at each radial cell on a shared mesh. Cells contain
// h, 1/r_l, 1/r_r, -V_l/c, -V_r/c. The weighted dipole source is stored
// separately so changing angular channel never repacks the radial table.
// The 4th-order Magnus coefficients are affine in e/c, since the common
// energy matrix commutes with itself. Reuse those coefficients over lanes.
extern "C" int fast_radial(const double* cells, std::size_t size,
            const double* source, std::size_t nsrc, double c, int kappa,
            const double* e, std::size_t count, double seed, double* out, std::size_t nout) {
    if (!cells || !source || !e || !out || size==0 || size%5 || nsrc%4 ||
        nsrc/4!=size/5 || !count || nout%3 || nout/3!=count || !kappa ||
        !(c>0.) || !std::isfinite(seed)) return 1;
    constexpr int lanes=32;
    for(std::size_t first=0; first<count; first+=lanes) {
        int n=static_cast<int>(std::min<std::size_t>(lanes,count-first));
        double w[lanes],p[lanes],q[lanes],acc[lanes];
        for(int j=0; j<n; ++j) {
            w[j]=e[first+j]/c;
            p[j]=1.; q[j]=seed; acc[j]=0.;
        }
        for (std::size_t i=0; i<size/5; ++i) {
            const double *s=cells+5*i, *r=source+4*i;
            double h=s[0],g=h*.5,t=-.14433756729740644113*h*h;
            double l=-kappa*s[1], o=-kappa*s[2];
            double b1=2*c+s[3], b2=2*c+s[4], d1=-s[3], d2=-s[4];
            double a=g*(l+o)+t*(b1*d2-b2*d1);
            double b0=g*(b1+b2)+2*t*(l*b2-o*b1);
            double d0=g*(d1+d2)+2*t*(o*d1-l*d2);
            double u0=g*(r[0]+r[2])+t*(r[0]*o+r[1]*d2-r[2]*l-r[3]*d1);
            double v0=g*(r[1]+r[3])+t*(r[0]*b2-r[1]*o-r[2]*b1+r[3]*l);
            double be=h+2*t*(l-o),de=-h+2*t*(l-o);
            double ue=t*(r[3]-r[1]),ve=t*(r[0]-r[2]);
            for(int j=0; j<n; ++j) {
                double b=b0+be*w[j], d=d0+de*w[j];
                double u=u0+ue*w[j], v=v0+ve*w[j];
                double z=a*a+b*d, k=1.+z/12., inv=1./(k*k-.25*z);
                double x=((k+.5*a)*p[j]+.5*b*q[j])*inv;
                double y=((k-.5*a)*q[j]+.5*d*p[j])*inv;
                p[j]+=a*x+b*y;
                q[j]+=d*x-a*y;
                acc[j]+=u*x+v*y;
            }
        }
        for (int j=0; j<n; ++j) {
            if (!std::isfinite(acc[j]) || !std::isfinite(p[j]) || !std::isfinite(q[j])) return 2;
            out[3*(first+j)]=p[j];
            out[3*(first+j)+1]=q[j];
            out[3*(first+j)+2]=acc[j];
        }
    }
    return 0;
}
