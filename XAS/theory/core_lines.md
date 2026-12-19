# 同一电荷下的 Kα 发射检验

**六个元素的两条计算线都低于 NIST 的原子理论值，也低于表列实测线。** 两条线的残差可部分相消。例如 Fe 对实测线分别低 4.080 和 3.985 eV，两线间距只低 0.095 eV。把连续态零点移到另一个位置不能改变同电荷发射能。结果只作自由原子模型诊断，禁止用于调节吸收边、移动光子能量轴或给材料打分。

## 方程和适用条件

按[预设方案](../docs/superpowers/plans/2026-12-19-lines.md)使用[自洽相对论原子](rel_atom.md)。点核、球平均、无自旋极化，采用 SRD 141 的历史光速 137.0359895 原子单位和 [CODATA 2022](https://physics.nist.gov/cgi-bin/cuu/Value?hartrev) 的 27.211386245981 eV/Eh。Ti、Fe、Cu 的外层取 3d²4s²、3d⁶4s²、3d¹⁰4s¹，Zr、Nb、Pd 取 4d²5s²、4d⁴5s¹、4d¹⁰。按 2j+1 分配同一 nl 壳的占据。

各自独立收敛中性原子总能 E₀ 和三个 Z−1 电子的总能 Eₖ、E₂、E₃。K、L₂、L₃ 分别移除 1s₁/₂、2p₁/₂、2p₃/₂ 电子一个，其余壳层占据固定，所有旋量允许弛豫。L 空穴时 1s 占据为 2，字段 `core_hole` 只数 1s 空穴，故为 0。K 孔势只用于初始化带电体系。各能量都扣除了电子静质量。

- 电离能 Iᵢ = Eᵢ − E₀，游离电子取真空静止极限。
- Kα₁ 即 KL₃，ω₁ = Eₖ − E₃。Kα₂ 即 KL₂，ω₂ = Eₖ − E₂。这里 ω 以能量表示。按 [NIST 跃迁定义](https://physics.nist.gov/PhysRefData/XrayTrans/Html/transition.html)，空穴从 K 转到 L，电子运动方向相反。
- 分裂 ω₁ − ω₂ = E₂ − E₃，消去了整个 K 孔态。对所有电子加同一能量 C 使总能改变 N C，两发射能及其分裂不变。比较不同电子数的电离能时还须同步变换电子库的参考零点。

旋量重建独立于本征值求和。直接计算径向 Dirac 动能、核吸引、Hartree 和交换关联能之和，并与 SCF 总能逐态核对。报告的 `extrapolated_terms_eV` 保存各分量作差，单项不对应独立可测的机制。以 Nb 的 KL₃ 为例，四项依次是 −17450.806、34931.767、−1032.181、162.720 eV，合为 16611.500 eV。

另在 2400 个径向区间内固定 Z−1，令 1s 占据为 1+t，目标 2p 支为 2j+1−t。[Janak 导数](https://doi.org/10.1103/PhysRevB.18.7165)在同一可微的自洽占据支给出 dE/dt = ε₁ₛ − ε₂ₚ。由 t 从 0 到 1 积分 ε₂ₚ − ε₁ₛ，独立求发射能。五点 Simpson 与同网格端点差最大 0.000674 eV 以内。仅用中点，Nb KL₃ 会高 0.633 eV。积分检验同一泛函的内部一致性。

## 外部比较

[NIST SRD 128](https://www.nist.gov/pml/x-ray-transition-energies-database) 逐元素链接在下表。单位 eV，残差一律取计算减参考，线序固定为 Kα₁、Kα₂。原始表值、括号不确定度和参考编号保留在 [JSON](../results/core_lines.json) 每项的 `reference` 中。事前已查阅参考，属于公开诊断。没有把理论或测量值输入自洽求解。

| 元素 | 计算 Kα₁ | 计算 Kα₂ | 计算分裂 | 理论残差 α₁ / α₂ | 实测线残差 α₁ / α₂ | 实测分裂残差 |
|---|---:|---:|---:|---:|---:|---:|
| [Ti](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Ti&trans=All&units=eV) | 4508.562 | 4502.553 | 6.009 | −1.818 / −1.517 | −2.337 / −2.368 | +0.030 |
| [Fe](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Fe&trans=All&units=eV) | 6399.926 | 6387.041 | 12.884 | −3.204 / −2.469 | −4.080 / −3.985 | −0.095 |
| [Cu](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Cu&trans=All&units=eV) | 8044.956 | 8023.895 | 21.062 | −3.154 / −4.485 | −2.866 / −3.947 | +1.081 |
| [Zr](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Zr&trans=All&units=eV) | 15770.937 | 15683.696 | 87.241 | −3.933 / −6.914 | −3.977 / −6.949 | +2.972 |
| [Nb](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Nb&trans=All&units=eV) | 16611.500 | 16514.242 | 97.258 | −4.150 / −7.108 | −3.660 / −7.038 | +3.378 |
| [Pd](https://physics.nist.gov/cgi-bin/XrayTrans/search.pl?element=Pd&trans=All&units=eV) | 21174.262 | 21012.895 | 161.367 | −2.988 / −7.715 | −2.818 / −7.255 | +4.437 |

**Theoretical Energy** 为[自由原子理论](https://physics.nist.gov/PhysRefData/XrayTrans/Html/theoretical.html)，含 Dirac–Fock、有限核尺寸、磁相互作用和迟滞、关联及辐射贡献。部分贡献经插值，开放壳层涉及组态平均。Nb 的 K、L₂、L₃ 电离残差依次为 −15.732、−8.624、−11.572 eV，共同偏低在发射能中部分抵消。理论表的 K−L 与表列 KL 最大相差约 0.01 eV，舍入量级的差异已单列。

**Experimental Energy – Direct** 的[实测发射线](https://physics.nist.gov/PhysRefData/XrayTrans/Html/experimental.html)沿用数据库的实验汇编口径，例如 [Fe 和 Cu 的原始测线论文](https://doi.org/10.1103/PhysRevA.56.4554)。[原始引用表](https://physics.nist.gov/PhysRefData/XrayTrans/Html/refs.html)中 Zr 的来源 3 为私人通信。逐条测线未必有可核对的样品和峰形元数据，不将所有线当成孤立原子重心、同一块金属箔或同一仪器的峰最大值。六种元素的 Direct **边**按 [NIST 定义](https://physics.nist.gov/PhysRefData/XrayTrans/Html/combined.html)来自固体。Nb 直接 K 边减直接 L₃ 边比直接 KL₃ 低 2.799 eV，不能拿边的差冒充发射实测。Ti 直接 L₂、L₃ 表列同值，原样保留。未使用 Combined 列。

**Vapor** 仅 Cu 有 K、L₂、L₃ 边，对应残差 −5.910、−1.615、−2.477 eV。六元素均无此栏的 KL 双线数据，缺项保留为空缺。没有按独立高斯误差计算分裂显著性，原始校准可能相关。

## 复验与结论边界

对数格点分别取 1200、2400、4800 个区间，端点为 10⁻⁹ 和 48 bohr。每对相邻网格采用 (4E₂ₙ−Eₙ)/3，后两次外推的差最大 2.485×10⁻⁵ eV。这是网格敏感度，不能视为完整误差条。旋量独立重建与本征值求和最大差 1.76×10⁻¹⁰ Eh。所有数值门槛见报告 `limits`。模型仍缺非球形及多重态、有限核、显式磁迟滞与辐射效应、晶体屏蔽和实际峰形。不能唯一归因于其中一项。此处没有计算荧光强度、材料吸收边或拟合修正。

在 XAS 根目录执行

```sh
python3 -B -m unittest discover -s tests -p test_core_lines.py
python3 -B -m experiments.core_lines_check
python3 -B -c 'import json; from experiments.core_lines_check import verify; print(verify(json.load(open("results/core_lines.json")), recompute=True))'
```

`verify(report)` 重建能差、积分、参考和数值门槛，`passed` 仅说明数值自洽。若同时改动一个元素的全部动能、总能和旋量重建能，加上同一常量，所有差分仍可能一致。测试包含这一反例。审核外来结果须使用 `recompute=True` 重跑 108 个自洽态，逐态核对总能和旋量能至 10⁻⁷ Eh、各分量和本征值至 10⁻⁶ Eh。完整复算仍沿用同一求解器，不能替代第三方物理验证。
