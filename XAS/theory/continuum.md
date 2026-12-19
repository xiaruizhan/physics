# 从光电子波到电流

## 连续态的两条独立计算

采用原子单位，固定无限质量点核、单个氢原子和电偶极长波极限。束缚态可用[有限盒](hydrogen.md)计算。电离部分需要出射连续谱的绝对权重。此处不把正能盒谱展宽来代替散射态。

光电子波数 $k\geq0$，光子能量 $\omega=(1+k^2)/2$。$u_{1s}=2r\exp(-r)$，按能量 δ 归一的正规解 $u_{E1}=\sqrt{2/(\pi k)} F_1(-1/k,kr)$ 满足

$$
u''=(2/r^2-2/r-k^2)u,\qquad
u=r^2\sum_{n=0}^\infty a_n r^n .
$$

将 [NIST DLMF 33.2](https://dlmf.nist.gov/33.2) 中正规 Coulomb 函数的原点系数与能量归一因子合并得到

$$
a_0=\frac23\sqrt{\frac{1+k^2}{1-\exp(-2\pi/k)}},
\quad a_{-1}=0,\quad a_n=-\frac{2a_{n-1}+k^2 a_{n-2}}{n(n+3)}.
$$

这避免在阈值分别计算发散量和消失量。代码以 16 项展开构造前两格，用 Numerov 法外推，Simpson 积分径向矩阵元。截断半径仅限制指数衰减的初态源的积分，电子没有在端点反射。对 z 偏振，每 Hartree 的振子强度密度和截面满足

$$
\frac{df}{dE}=\frac{1+k^2}{3} \left|\int u_{E1}\,r\,u_{1s}\,dr\right|^2,\qquad
\sigma=2\pi^2\alpha a_0^2 \frac{df}{dE}.
$$

最后一个公式中 $a_0$ 指玻尔半径。常数取自 [CODATA 2022](https://physics.nist.gov/cuu/pdf/all.pdf)。1 Mb = 10⁻²² m²。另一条路径使用[氢样光电离解析式](https://www.mdpi.com/2218-2004/9/4/73)的等价原子单位表达

$$
\frac{df}{dE}=\frac{256\exp[-4\arctan(k)/k]}{3(1+k^2)^4[1-\exp(-2\pi/k)]}.
$$

在阈值取右极限。81 个 $k\in[0,4]$ 上，径向格数从 400 增至 6400，最大相对误差从 2.33×10⁻⁴ 降至 7.55×10⁻¹⁰ 以下。半径从 32 增至 40 bohr，步长 0.005 不变，最大变化 6.09×10⁻¹⁰。有限截断与传播误差共同存在。仅在该网格和模型内成立。

另取[氢 Lyman 系列振子强度](https://astronomy.nmsu.edu/cwc/Teaching/ASTR605/Lectures/atomicphys.pdf#page=58)，求和至 $n=100000$。把 $[0,\infty)$ 用 $k=(1+x)/(1-x)$ 映至有限区间，96 点 Gauss–Legendre 积分解析连续态，注意 $dE=k\,dk$。束缚和连续贡献分别为 0.56500415、0.43499585。两者和为 0.999999999922。此项是解析归一自检，独立传播的验证来自逐点误差。氢阈值在紫外，不能将其精度外推到凝聚态 K 边。

## 有限通带、照明和厚度

每个设定 $i$ 具有非负响应 $R_{ij}$，包含能量采样权重，入射通量 $\phi_j$。光斑内相互独立的路径权重 $p_h$ 和面数密度 $n_h$。已知暗场与增益时，

$$
\tau_i=-\log\frac{\sum_j R_{ij}\phi_j\sum_h p_h e^{-n_h\sigma_j}}{\sum_j R_{ij}\phi_j},
\qquad I_{t,i}=b_t+g(I_{0,i}-b_0)e^{-\tau_i}.
$$

[高精度 X 射线透射测量综述](https://www.ph.unimelb.edu.au/~chantler/opticshome/xrayopt/ChantlerXERTReviewQ2XAFS.pdf)讨论了有限带宽对测量的影响。此实验假定两路光谱响应相同或已校准，未模拟二次荧光、饱和及相关噪声。实现保留零权重，用对数求和处理高光学厚度。不得把未核定的表头数字自动当作增益。计数、电流与导出的吸光度各自建模。

反例是显式构造的。$n_1=0.1,n_2=0.9$，单位 $10^{22}$ atoms/m²，各占一半。混合透射率 $T=\langle\exp(-n\sigma)\rangle$。定义等效均匀截面 $\sigma'=-\log T/\langle n\rangle$。在原厚度处两者在任何线性通带积分前后相等。加倍时真实透射率和替代值相差 $\mathrm{Var}[\exp(-n\sigma)]$。该替代截面是数学构造，不代表另一种已知材料。用 0.45 eV 高斯标准差和固定斜入射谱密度，计算 16–38 eV、89 点。初始差 < 10⁻¹²，加倍后光学厚度 MAE 为 0.20053。这说明可以设计区分竞争模型的实验，不能从一次拟合直接推断材料机制。
