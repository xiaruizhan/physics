# 自洽相对论原子与 K 壳电离

## Nb 的数值结论

把点核 Dirac 方程用于全部占据轨道，由大小分量共同更新屏蔽势，再分别求解中性、半个和一个 1s 空穴。下表是孤立 Nb 固定组态的网格外推结果，能量为 eV。没有对照实验调节能量零点。

| 模型 | 中性 $-\epsilon_{1s}$ | 半孔 $-\epsilon_{1s}$ | 带电 ΔSCF | 三点占据积分 |
|:--|--:|--:|--:|--:|
| 非相对论 LDA | 18334.012 | 18588.183 | 18587.706 | 18587.696 |
| 自洽相对论 RLDA | 18699.422 | 18975.226 | 18974.938 | 18974.929 |
| 两模型之差 | 365.410 | 387.043 | 387.233 | 387.233 |

这里的 387.233 eV 是两套模型各自重新求解之后的差值，包含相对论动能、交换和所有占据态对自洽势的反馈。它不能作为加到其他计算上的通用修正。中性 1s 轨道能与带电 ΔSCF 也是两个不同物理量。[冻结势计算](../src/dirac.py) 只在已有非相对论势中求解一个 1s 本征对，适合用来隔离其中一部分效应。

**18974.938 eV 是把一个 1s 电子从指定孤立原子移至真空的约束电离能估计。** 模型只允许其他轨道弛豫，没有把激发电子放回固体。它没有晶格、金属费米能、固体屏蔽、激子、温度、仪器响应或实测边位定义。即使与金属箔的某个特征接近，也可能是不同物理误差相消。NIST 验证的是同一近似下的中性原子数值，无法独立证明这个带电末态的准确性。

[预先冻结的方案与判据](../docs/superpowers/plans/2026-12-19-rel-atom.md) · [求解器](../src/rel_atom.py) · [复算脚本](../experiments/rel_atom_check.py) · [原始网格与结果](../results/rel_atom.json)

## 方程、组态和能量约定

采用 [NIST SRD 141 的 RLDA 方程 32–34](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-0)，保留自旋轨道分裂和小分量对密度的贡献。[历史常数说明](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-5) 给出 $c=137.0359895$ 原子单位。本模块复算参考表时沿用这一取值。eV 换算单独采用 2022 CODATA 的 $1 E_h=27.211386245981$ eV。历史光速与现代换算常数的选择在结果文件里分别标明。

设 $\psi=(G\Omega_{\kappa m}, i F\Omega_{-\kappa m})^T/r$，减去静质量能，正能电子连续谱阈值在 0。取点核、球对称、无自旋极化，$V=-Z/r+V_H+v_{xc}$。有

$$
F'-\kappa F/r=-(\epsilon-V)G/c,\qquad
G'+\kappa G/r=(\epsilon-V+2c^2)F/c,
\quad \int (G^2+F^2)dr=1 .
$$

当 $j=l-1/2$ 时 $\kappa=l$，当 $j=l+1/2$ 时 $\kappa=-(l+1)$。从[原子构型表](atom.md)取 $f_{nl}$，再按简并度分配 $f_{n\kappa}=f_{nl}(2j+1)/(2(2l+1))$。例如 Nb 为 [Kr] 4d⁴ 5s¹，4d 的 $j=3/2,5/2$ 两支分别占 1.6 和 2.4。对 $h=0,1/2,1$ 仅把 1s 占据改成 $2-h$。每次全部轨道重新自洽，体系净电荷为 $+h$。普通 Nb⁺ 参考表移走的是 5s 价电子，不能用于 K 孔验证。

径向密度 $P=4\pi r^2\rho=\sum f_{n\kappa}(G^2+F^2)$。Hartree 和无极化 VWN V 相关沿用[非相对论定义](atom.md)。交换按 [MacDonald 与 Vosko](https://doi.org/10.1088/0022-3719/12/15/007) 计算，相应的能量和势因子见 [Čertík 等，式 64、65](https://arxiv.org/abs/1209.1752)。令 $b=(3\pi^2\rho)^{1/3}/c$，$m=\sqrt{1+b^2}$。

$$
\epsilon_x^{rel}=\epsilon_x^{NR}\left[1-\frac32
\left(\frac{bm-\operatorname{asinh} b}{b^2}\right)^2\right],
\qquad
v_x^{rel}=v_x^{NR}\left[\frac{3\operatorname{asinh}b}{2bm}-\frac12\right].
$$

低密度下用 $2b/3-b^3/5$ 展开第一个因子的内层比值，避免两项相减损失精度。单元测试用密度微分独立检查 $v_{xc}=d(\rho\epsilon_{xc})/d\rho$。

## 数值实现

1. 在 $t=\log r$ 上均匀分成 $N$ 段，默认 $r\in[10^{-9},48]a_0$。大分量在内部节点 $i$，小分量在半格点 $i+1/2$。大分量两端取零。有限区间在点核附近引入的截断误差另做边界检验。离散变量为 $p_i=\sqrt{r_i\Delta t}\,G_i$ 和 $q_m=\sqrt{r_m\Delta t}\,F_m$。
2. 取 $D=c(\partial_r+\kappa/r)$。在 $m=i+1/2$ 上，$D_{m,i}=c(-1/\Delta t+\kappa/2)/\sqrt{r_i r_m}$，$D_{m,i+1}=c(1/\Delta t+\kappa/2)/\sqrt{r_{i+1} r_m}$。反向块使用严格转置。点核在各自格点直接求值，屏蔽势在半格点取两端平均，紧邻边界时延续最近的内部值。
3. 得到实对称矩阵 $H=\left(\begin{smallmatrix}V_G&D^T\\D&V_F-2c^2\end{smallmatrix}\right)$。在位移 $s$ 下令 $B=(s+2c^2-V_F)^{-1}$。由 $(H-sI)(u,v)^T=(p,q)^T$ 消去小分量，求解
   $$
   (V_G-sI+D^TBD)u=p+D^TBq,\qquad v=B(Du-q).
   $$
   左侧是三对角矩阵。每次逆迭代线性存储，重复归一并以完整旋量的 Rayleigh 商更新位移。只对占据轨道求解。初猜取自[非相对论自洽程序](../src/atom.py)，NIST 数值从未进入初猜或迭代。
4. 对每支检查大分量的可分辨节点数 $n-l-1$、本征值落在 $-c^2<\epsilon<0$ 内、完整旋量变化及同 $\kappa$ 轨道正交性。节点计数忽略绝对幅度低于峰值 $10^{-7}$ 的尾部。此法对当前有限组态通过数值检验，不构成任意原子和激发态均无伪根的证明。
5. 用半格点势插值的转置把 $q_m^2$ 分回相邻节点，端点项分给唯一相邻内部节点。这样能保持电荷守恒，并使离散屏蔽能和小分量的势期望一致。以两次累积和计算球对称 Hartree 势，再对屏蔽部分作 Pulay 混合。用于验收的停止条件同时限制 $\max_i\min(1,Zr_i)|\Delta S_i|<10^{-10}E_h$ 和 $\max_i|\Delta S_i|<10^{-8}E_h$，其中 $S=V_H+v_{xc}$。普通接口的前一容差默认为 $10^{-8}E_h$。达到迭代上限仍未满足条件则置 `converged=False`。

总动能由带占据权的本征值和扣除核势、屏蔽势期望得到，再加电子核作用、Hartree 能和交换相关能形成总能。ΔSCF 为 $E(1)-E(0)$。沿同一固定占据路径，三点积分为 $-[\epsilon(0)+4\epsilon(1/2)+\epsilon(1)]/6$，推导和参照限制见[芯空穴占据检验](relaxation.md)。

## 数值验收、反例与局限

- **独立点核检验**。对单电子 $Z=41$，用精确解析式 $c^2\{[1+(Z/c)^2/(n-|\kappa|+\sqrt{\kappa^2-(Z/c)^2})^2]^{-1/2}-1\}$ 检查 1s、2p 两支。三项外推误差最大为 $6.46\times10^{-8} E_h$。
- **外部同模型核验**。[NIST 的 Nb 表](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-39) 中性总能为 $-3811.664288 E_h$，1s 为 $-687.191097 E_h$。求解器外推偏差依次为 $+9.04\times10^{-7}$ 与 $-1.98\times10^{-7} E_h$。两支 2p 与表的绝对差均低于 $2.4\times10^{-7} E_h$。H、He、O、Ti、Fe、Cu、Nb、Pd 八种中性原子与各自 RLDA 表的 1s 和总能最大绝对差分别为 $5.05\times10^{-7}$ 和 $1.63\times10^{-6}E_h$。这是同一个近似的数值复核。
- **网格和边界**。固定区间，分别取 1200、2400、4800 段。Nb ΔSCF 原始值为 18975.566、18975.095、18974.978 eV。按 $(4A_{4800}-A_{2400})/3$ 外推为 18974.938 eV，前后两对外推的差约 $7\times10^{-6}$ eV。改变区间到 $[10^{-10},68]a_0$ 后，四个外推能量估计的变化均小于 $3\times10^{-7}$ eV。这些差只反映计算内的稳定性。
- **占据反例**。若改成优先填满较低 $j$ 的 4d 支，Nb 中性 1s 和总能偏差分别变为 $+0.006921$ 与 $-0.013691 E_h$，均超出预设同组态验收阈值。电离能变为 18974.734 eV。这个差来自不同的约束占据，说明即使同一元素也必须固定占据口径。
- **交叉求解**。给定同一套 Nb 中性自洽场，另用[无节点相位边值方程](../src/dirac.py)求 1s。对 1200、2400 段，独立解与交错格点解相差 0.04211、0.01053 Hartree。差异按二阶缩小，外推后绝对差小于 $10^{-5} E_h$。这里用的是重新自洽的相对论势。
- **非相对论极限**。在 $c=10^5$ 原子单位下，有限网格仍可能产生虚假的 2p 分裂。测试要求加倍网格并外推后分裂小于 $2\times10^{-5} E_h$，同时回到中性非相对论 LDA 的 1s 数值。另故意让 Nb 一轮后停止，确保求解器能区分未收敛结果。

RLDA 保留本问题的径向 Dirac 结构和局域交换近似，仍缺少有限核尺寸、核反冲、超出局域泛函的电子关联和辐射效应。上述误差范围不能外推为这些缺项的物理上限。

## 离线复算和接口

在 XAS 根目录使用 NumPy 和 SciPy 运行

```sh
python3 -B -m unittest discover -s tests -p test_rel_atom.py
python3 -B -m experiments.rel_atom_check
```

```python
from src.rel_atom import solve

a = solve(41, intervals=2400, core_hole=0.0)
if not a.converged:
    raise RuntimeError(a.raw_residual)
for label, count in a.occupations.items():
    kappa = a.kappa[label]
    G, F = a.large[label], a.small[label]
    norm = G**2 @ a.weights + F**2 @ a.mid_weights
```

`a.r` 与 `a.midpoints` 是两套正半径格点，长度分别为 $N-1$ 和 $N$。`a.v` 是大分量格点上的有效势，不含离心项和静质量。标签如 `1s1/2`、`2p1/2`、`2p3/2`。`a.large_1s`、`a.small_1s` 和 `a.eps_1s` 可直接读取 1s 旋量及本征值。下游使用有限网格旋量时应再次检验其离散误差，外推的能量精度不自动传递给跃迁矩阵元。
