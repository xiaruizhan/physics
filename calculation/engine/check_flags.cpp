// Diagnostic only. Tests a known exactly representable solution without FEFF.
#include <cfenv>
#include <complex>
#include <cmath>
#include <iostream>
#include <vector>
using C=std::complex<float>;
extern "C" void cgesv_(int*,int*,C*,int*,int*,C*,int*,int*);
int main(){
    constexpr int mask=FE_INVALID|FE_DIVBYZERO|FE_UNDERFLOW|FE_OVERFLOW;
    for(int n:{16,304,432}){
        int nrhs=16,info=0;
        std::vector<int> piv(n);
        std::vector<C> a(n*n),b(n*nrhs,C(1.f,0.f));
        for(int i=0;i<n;i++) a[n*i+i]=C(1.f,0.f);
        std::feclearexcept(FE_ALL_EXCEPT);
        cgesv_(&n,&nrhs,a.data(),&n,piv.data(),b.data(),&n,&info);
        const int flags=std::fetestexcept(mask);
        if(info) return 1;
        for(auto x:b) if(x!=C(1.f,0.f)) return 2;
        std::cout<<"n="<<n<<" identity exact, invalid="<<bool(flags&FE_INVALID)
            <<" divide_by_zero="<<bool(flags&FE_DIVBYZERO)<<" overflow="<<bool(flags&FE_OVERFLOW)
            <<" underflow="<<bool(flags&FE_UNDERFLOW)<<'\n';
    }
}
