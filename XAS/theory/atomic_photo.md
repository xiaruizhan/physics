# 孤立中性原子 K 壳层的绝对光电截面

**先看失败。** 以球对称中性原子的 $-\epsilon_{1s}$ 为电离阈值，Ti、Fe、Cu、Nb 比 NIST 表的 K 边节点低 142–652 eV。在这四个表列边位下方 50 eV，模型已给出开放的 K 连续态。加密网格并扩大径向区域，阈值最大变化只有 0.036 eV。当前模型不能预测这些近边起点。与此同时，在四个远离边的光子能量上，K 壳截面与另一套原子理论值只差 0.64%–2.18%。这两项检验能区分强度量级与绝对能量基准的问题。

[原子自洽场](../src/atom.py) · [连续态与跃迁](../src/atomic_photo.py) · [复算](../experiments/atomic_photo_check.py) · [测试](../tests/test_atomic_photo.py) · [各点结果](../results/atomic_photo.json)

## 从核区到无穷远

本轮只考虑非相对论、电偶极、独立电子。初态来自全电子、球平均、无自旋极化的 Dirac 交换与 VWN V 相关局域密度近似，记为 `model='lda'`。末态使用同一中性冻结势，不含末态芯空穴。为检验这一近似的后果，始终用 $E_{\rm th}=-\epsilon_{1s}$，对目标谱不作能量平移或强度拟合。另一个[铌参考臂试验方案](../docs/superpowers/plans/2026-12-19-niobium.md)预先指定了仅含交换的 `model='x'`。两组共享连续态算法，各自保留不同的初态和结果。

以下用原子单位。光子能量为 $\Omega$，末态电子能量为 $\varepsilon=\Omega+\epsilon_{1s}$。只有 $\varepsilon>0$ 时取 $k=\sqrt{2\varepsilon}$ 求解。程序中未开放通道返回 0，另附布尔标记。恰在阈值的 0 是程序约定，尤其不能当作库仑连续谱的右极限。未计算离散束缚激发。

1. 将 $rV(r)$ 用三次样条插值，保留点核的 $1/r$ 奇性。输入 $u_{1s}=rR_{1s}$ 对单个电子满足 $\int_0^\infty |u_{1s}|^2dr=1$。
2. 从原点正则支出发，逐个光子能量求解 $p$ 波约化径向方程。设 $rV(r)=\sum_j c_jr^j$，取 $u=r^2\sum_n a_nr^n$。给定 $a_0=1$，用下列递推至八阶初始化前两点，所有负下标系数为零。

$$
u''=\left[\frac{2}{r^2}+2V(r)-k^2\right]u,\qquad
a_n=\frac{2\sum_{j=0}^{n-1}c_j a_{n-1-j}-k^2a_{n-2}}{n(n+3)}.
$$

3. 在均匀半径网格执行 Numerov 递推。令 $g=2/r^2+2V-k^2$、$q_i=(1-h^2 g_i/12)u_i$，则 $q_{i+1}=2q_i-q_{i-1}+h^2g_i u_i$。同一次传播用 Simpson 权重累积径向积分。只保留最近两步和用于外区投影的 160 个取样点，避免存储全部径向波函数。
4. 在外侧 10% 半径上检查 $rV\to -Q$ 和芯态衰减。中性短程模型 $Q=0$ 使用单位振幅自由波 $F=x j_1(x)$、$G=-x y_1(x)$，$x=kr$。对解析氢控制 $Q=1$，使用[库仑波定义](https://dlmf.nist.gov/33.2)及[大半径渐近式](https://dlmf.nist.gov/33.11)，取出射解的实部和虚部为两支。常数相位改变两系数的方向，不改变其范数。令 $\eta=-Q/k$，$b_0=1$，实现中采用

$$
H^+(x)\sim e^{i[x-\eta\ln(2x)]}\sum_{n=0}^{24}\frac{b_n}{x^n},\qquad
b_n=b_{n-1}\frac{n(n-1)-2-\eta^2+i(2n-1)\eta}{2in}.
$$

5. 在外区将解投影为 $AF+BG$。系数只由数值波函数决定。对角度归一的 $p$ 波，径向连续态满足 $\langle u_\varepsilon,u_{\varepsilon'}\rangle=\delta(\varepsilon-\varepsilon')$，因此整体乘数为 $\sqrt{2/(\pi k)}/\sqrt{A^2+B^2}$。额外的 $1/\sqrt{k}$ 来自动量到能量的变量变换。若剩余势过大、两支近线性相关、库仑级数末项过大或投影残差过大则拒绝计算。有限外区检验不能代替任意势下的散射误差界，极低动量的库仑支需要另行扩展。

## 振幅、占据数和截面单位

对 $s$ 初态，沿固定方向的电偶极角因子平方为 $1/3$。用已按能量归一的 $p$ 波计算长度规范截面

$$
\sigma_K(\Omega)=N_{1s}\frac{4\pi^2\alpha}{3}\,\Omega a_0^2
\left|\int_0^\infty u_{\varepsilon,1}(r)\,r\,u_{1s}(r)\,dr\right|^2.
$$

中性 Ti、Fe、Cu、Nb 取 $N_{1s}=2$，氢取 1。$1\,{\rm Mb}=10^{-22}\,{\rm m^2}=10^{-18}\,{\rm cm^2}$。K 壳层质量衰减贡献为 $\sigma_K[{\rm Mb}]\times10^{-18}N_A/M$，单位 cm²/g，$M$ 按 [CIAAW 标准原子量](https://ciaaw.org/atomic-weights.htm)取 g/mol。程序没有从实验或参考表反算任何归一因子。

**两个解析控制。** 采用 $u_{1s}=2r e^{-r}$、$\epsilon_{1s}=-1/2$。末态也处于库仑势时，对照[氢样离子的光电离公式](https://www.mdpi.com/2218-2004/9/4/73)及[独立的 Stobbe 实现](../src/continuum.py)。另将末态设为自由波。由三角函数的拉普拉斯积分可得

$$
\int_0^\infty 2r^2e^{-r}\left(\frac{\sin kr}{kr}-\cos kr\right)dr
=\frac{16k^2}{(1+k^2)^3},\qquad
\frac{df}{d\varepsilon}=\frac{512k^3}{3\pi(1+k^2)^5}.
$$

自由末态只测试波函数与积分，两种不同势并不代表同一氢原子的自洽激发。四个库仑测试动量的最大相对截面误差为 $4.54\times10^{-9}$，六个自由动量的最大误差为 $4.42\times10^{-9}$。另以 $Z=41$ 的单电子氢样离子检查半径和能量缩放。它与中性 Nb 的自洽场不同。

## 两种独立对照各自回答什么

第一组只比较 K 壳光电通道。链接指向 xraylib 所收录 Kissel 文件的 `*BLOCK:K` 至对应数据行。原文件单位是 barn/电子，乘两个电子、除 $10^6$ 转为 Mb/原子。每个能量都是原表节点。两种方法的近似并不相同，数值差是理论间差异，不可当作实验精度。

|元素|光子能量|本次 K，Mb/原子|Kissel K，Mb/原子|相对差|
|---|---:|---:|---:|---:|
|Ti|6 keV|0.02967962|[0.03034020](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/022_pe0sl#L606-L670)|−2.18%|
|Fe|8 keV|0.02434286|[0.02471500](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/026_pe0sl#L690-L756)|−1.51%|
|Cu|10 keV|0.01951057|[0.01975378](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/029_pe0sl#L554-L619)|−1.23%|
|Nb|20 keV|0.00998077|[0.01004476](https://github.com/tschoonj/xraylib/blob/17c3e7287a750bdda3e78ba088ad54e56000e69e/data/kissel/041_pe0sl#L683-L745)|−0.64%|

第二组比较能量位置，并列给出上表相同能量下的衰减量级。NIST 的 K 节点用于指出名义能区，不能直接等同孤立原子的精确电离能、某束线的拐点或特定晶体的首次跃迁。NIST 总衰减包含其他壳层及散射，本次 K 贡献与其不相减打分。

|元素|计算阈值 eV|NIST K 节点 eV|差 eV|本次 K 贡献 cm²/g|NIST 总衰减 cm²/g|
|---|---:|---:|---:|---:|---:|
|Ti|4823.96|[4966.4](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z22.html)|−142.44|373.40|432.3|
|Fe|6917.85|[7112.0](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z26.html)|−194.15|262.51|305.6|
|Cu|8729.13|[8978.9](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z29.html)|−249.77|184.90|215.9|
|Nb|18334.07|[18985.6](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z41.html)|−651.53|64.69|77.12|

**误差分解的下一步。** 本轮四元素均测 K 表节点前后 50 eV、节点及远端一个能点。保持初态不变，将传播步长减半，十六个点的最大截面相对变化约 $1.76\times10^{-8}$。再将原子网格从 2400 点、40 个玻尔半径改为 3600 点、50 个玻尔半径，最大相对变化约 $1.18\times10^{-6}$。该联合变化只检查两组离散间的敏感性，不能证明绝对误差上界。结果文件的 `passed` 仅对应这些数值检验和解析解。

目前的阈值误差足以使光子在实际边前就打开模型 K 通道。应首先在相同原子上分开检验相对论、初末态总能差与空穴弛豫，再研究动态屏蔽和固体环境。透射计数还需要补齐其余壳层、散射、样品几何和探测器通带。不得用 NIST 总量减去本次 K 壳再填回模型。

## 复算

在 XAS 目录中执行。默认只向标准输出写汇总，显式传入 `--write` 才更新结果。

```sh
python3 -B -m unittest discover -s tests -p test_atomic_photo.py -v
python3 -B -m experiments.atomic_photo_check
```

```python
from src import atom
from src.atomic_photo import photoionization, mass_attenuation

a = atom.solve(41, model="lda")
if not a.converged:
    raise RuntimeError("unconverged atom")
s = photoionization(a.r, a.v, a.u1s, a.eps_1s, [18985.6, 20000.])
print(s.threshold_eV, s.open_channel, s.sigma_Mb)
print(mass_attenuation(s.sigma_Mb, 92.90637))
```
