# 球对称全电子原子初态

[求解器](../src/atom.py) 从核电荷和指定占据出发，计算孤立原子的自洽屏蔽势、约化径向轨道和基态总能。**1s 轨道本征值不能直接充当实验 K 边。** [独立检验](../experiments/atom_check.py) 只把同一泛函的全电子计算与 NIST 数值基准比较。[带电芯空穴检验](relaxation.md) 单独改变占据。

## 物理约定与占据

采用原子单位，半径用 $a_0$，能量用 $E_h$，体密度用 $a_0^{-3}$。核为无限质量点核。只考虑非相对论、无自旋极化的球平均态。每个壳层的 $f_{nl}$ 个电子均摊到 $2(2l+1)$ 个自旋和磁量子态。固定下表所列中性构型，在这个限制下求自洽驻点。未搜索其他构型或自旋多重度。参考值来自 [NIST SRD 141](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations) 的中性原子 LDA 列，按原表保留六位小数，见 [Kotochigova 等人的研究](https://doi.org/10.1103/PhysRevA.55.191)。

| 来源 | 组态 | NIST 总能 | NIST 1s 本征值 |
|:--|:--|--:|--:|
| [H](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-0) | 1s¹ | −0.445671 | −0.233471 |
| [He](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-1) | 1s² | −2.834836 | −0.570425 |
| [O](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-6) | [He] 2s² 2p⁴ | −74.473077 | −18.758245 |
| [Ti](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-21) | [Ar] 3d² 4s² | −847.277216 | −177.276643 |
| [Fe](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-25) | [Ar] 3d⁶ 4s² | −1261.093056 | −254.225505 |
| [Cu](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-28) | [Ar] 3d¹⁰ 4s¹ | −1637.785861 | −320.788520 |
| [Nb](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-39) | [Kr] 4d⁴ 5s¹ | −3751.196175 | −673.762530 |
| [Pd](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-44) | [Kr] 4d¹⁰ | −4935.368406 | −860.134909 |

[Ar] 含满占据的 1s、2s、2p、3s、3p，[Kr] 再加满占据的 3d、4s、4p。求解保留这些核心轨道。参考能量没有进入求解器。

## 方程和能量泛函

写 $u_{nl}(r)=r R_{nl}(r)$，$\int_0^R u_{nl}^2 dr=1$。定义径向电子数密度 $P=\sum_{nl} f_{nl}u_{nl}^2$ 和体密度 $\rho=P/(4\pi r^2)$。球对称 Kohn–Sham 方程为

$$
\left[-\frac12\frac{d^2}{dr^2}+\frac{l(l+1)}{2r^2}
-\frac{Z}{r}+V_H(r)+v_{xc}(\rho)\right]u_{nl}=\epsilon_{nl}u_{nl},
\quad
V_H(r)=\int_0^R\frac{P(s)}{\max(r,s)}\,ds.
$$

输出的 `v` 包含点核、Hartree 和交换相关势，不包含离心势。总能与求导出的势使用同一套密度和权重

$$
E=T_s-Z\int\frac{P}{r}dr+\frac12\int P V_H dr+\int P\,\epsilon_{xc}(\rho)dr,\quad
v_{xc}=\frac{d(\rho\epsilon_{xc})}{d\rho}.
$$

- `model='bare'` 只含一个电子，关闭 Hartree、交换和相关项，给出无自作用的类氢对照。$Z>1$ 时对应离子。
- `model='x'` 是默认值，包含 Hartree 和无极化 Dirac 交换。$v_x=-(3\rho/\pi)^{1/3}$，$\epsilon_x=3v_x/4$。
- `model='lda'` 另加 [Vosko、Wilk、Nusair 的均匀电子气相关能](https://escholarship.org/uc/item/23j4q7zm)，采用[无极化 VWN V 分支](https://www.lct.jussieu.fr/pagesperso/reinh/labo/manuals/molpro/node146.html)，与 [NIST 的 LDA 约定](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-0) 交叉检验。系数来自该已发表参数化，没有根据 XAS 数据拟合。

令 $x=\sqrt{r_s}=[3/(4\pi\rho)]^{1/6}$，$X=x^2+bx+c$，$Q=\sqrt{4c-b^2}$，$F=2\arctan[Q/(2x+b)]/Q$。取 $A=0.0310907, b=3.72744, c=12.9352, x_0=-0.10498$。实现中的解析导数与能量一致

$$
\epsilon_c=A\left[\ln\frac{x^2}{X}+bF-
\frac{b x_0}{X(x_0)}\left(\ln\frac{(x-x_0)^2}{X}+(b+2x_0)F\right)\right],
\quad
v_c=\epsilon_c-\frac{A}{3X}\left(c-\frac{b x_0 x}{x-x_0}\right).
$$

## 径向离散与自洽

边界为 $u(0)=u(R)=0$。取 $N=2400$ 个内部点，默认 $R=40,\ \beta=8$。

$$
r_i=R\,\frac{\exp[\beta i/(N+1)]-1}{\exp(\beta)-1},
\quad h_i=r_i-r_{i-1},\quad w_i=(h_i+h_{i+1})/2.
$$

第一点严格大于零，约为 $4.48\times10^{-5}a_0$。网格不采样奇点，也不软化库仑势。动能用分段线性弱式 $\sum_i (u_i-u_{i-1})^2/(2h_i)$，离心势单独计入动能。以梯形权重近似质量矩阵，用 $y_i=\sqrt{w_i}u_i$ 将广义本征问题化为实对称三对角矩阵。其径向微分部分的对角元与邻接元分别为

$$
T_{ii}=\frac{1/h_i+1/h_{i+1}}{2w_i},
\qquad
T_{i,i+1}=-\frac{1}{2h_{i+1}\sqrt{w_i w_{i+1}}}.
$$

每个角动量通道调用 SciPy 的 `eigh_tridiagonal`，用二分和逆迭代只取占据态。$q_i=w_iP_i$。Hartree 项用从左、从右两次累积和求出 $\sum_{j\le i}q_j/r_i+\sum_{j>i}q_j/r_j$，避免构造稠密库仑矩阵。起始屏蔽势 $(Z-1)(1-\exp(-Z^{1/3}r))/r$ 仅用于初猜。

每轮固定点核，只对 $S=V_H+v_{xc}$ 使用带阻尼的 [Pulay 外推](https://doi.org/10.1002/jcc.540030413)。用最多七个历史残差作约束最小二乘，系数和为 1，若绝对值之和超过 20 则清空历史退回线性混合。停止条件为 $\max_i|S_i^{out}-S_i^{in}|<\text{tol}$。接口默认 $10^{-7} E_h$，验收采用 $10^{-9} E_h$。返回的 `v` 即最后一次本征求解所用的势。若 120 次仍未收敛，保留轨道和残差历史，明确置 `converged=False`。

## 独立检验及局限

[数值记录](../results/atom.json) 中八种原子在 1200、2400、4800 点下均达到自洽条件。保持原网格不动，将径向边界延长至约 59.67 bohr，2400 点基准的总能或 1s 变化最大约 $4.2\times10^{-10}E_h$。此结果只约束已占据束缚态。

- **外部对照** 使用 $h\propto 1/(N+1)$ 的二阶 Richardson 外推，$q=(4801/2401)^2$，$E_{ext}=(qE_{4800}-E_{2400})/(q-1)$。八个总能和 1s 本征值与 NIST 表的最大差分别为 $4.82\times10^{-7}$ 和 $4.60\times10^{-7}E_h$。已接近表中六位小数的舍入尺度。**这些是外推结果。** 例如 Pd 的 2400 点 1s 值比表值低约 $0.00287E_h$，直接传给下一步的势与轨道仍有离散误差。
- **守恒与驻点** 检查电荷积分、同角动量态正交、离散本征方程、能量双重计数、密度非负及中性势尾。连续尺度变化给出维里检验 $2T_s+E_{nuc}+E_H+3\int P(v_{xc}-\epsilon_{xc})dr=0$。最大归一化偏差约 $2.54\times10^{-7}$。
- **独立解析与变分对照** 类氢 $1s$ 的解析轨道为 $2 Z^{3/2}r e^{-Zr}$，能量为 $-Z^2/2$。对 $Z=1,26,41$ 检查能量、波函数和同一网格中试探态 $r e^{-0.8 Zr}$ 的 Rayleigh 商。离散最小值不得超过同一离散试探值。梯形质量矩阵允许偏离连续变分上界。
- **模型失效** 无自作用 H 的总能趋于 $-0.5 E_h$。同一 H 的无极化交换模型和 LDA 分别给出约 $-0.406535$ 与 $-0.445671 E_h$。开放壳层的自作用与自旋平均误差保留在这里，不能借助数值收敛消除。另强制 Fe 在一次迭代后中断，残差约 17.3 Hartree，验收要求它明确返回未收敛。

## 复算和下游接口

本地使用 NumPy 2.4.6 与 SciPy 1.18.1。在 XAS 根目录运行

```sh
python3 -B -m unittest discover -s tests -p test_atom.py
python3 -B -m experiments.atom_check
```

```python
from src import atom

a = atom.solve(26, model="lda", tol=1e-9)
if not a.converged:
    raise RuntimeError(a.residual)
r, v, u1s, eps_1s = a.r, a.v, a.u1s, a.eps_1s
```

这里的势只代表孤立、非相对论原子。芯空穴、电离电子、固体化学环境、能量零点和相对论效应需要单独说明。通过本检验不会获得材料实验分数。
