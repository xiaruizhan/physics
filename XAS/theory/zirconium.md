# 锆参考箔的留出检验

[冻结协议](../docs/superpowers/plans/2026-12-19-zr.md) · [两阶段程序](../experiments/zirconium.py) · [列隔离与反例测试](../tests/test_zirconium.py)

**检验问题**　从铌开发组迁移到锆，能否用中性孤立原子的全壳相对论光电截面、箔厚和邻近扫描给出的条件传递，预测下游电离室的已扣偏置读数？原方案和程序在目标开封前提交，本页追加结果。目标公开且曾被全库索引，属于研究过程中的留出，不能据此声称严格盲测或独立实验室复验。

## 按封存结果计分

[协议](https://github.com/xiaruizhan/physics/commit/281a845b6c7662cdc1d3520364c4ac546689dd85) → [程序与反例](https://github.com/xiaruizhan/physics/commit/ead204a7cbfa2bf7e99e42031932f28d26dbfe9d) → [预测摘要](https://github.com/xiaruizhan/physics/blob/bb6464d19c9af72448ddd4b3f04bd0eecac84145/XAS/results/zr-prediction.json) → [开封摘要](../results/zr-reveal.json)

|预定窗口|含全部原生点|平均绝对相对误差|平均有符号相对误差|
|---|---:|---:|---:|
|近边 17947.6 至 18097.6 eV|474|11.21%|+7.10%|
|远边 18897.6 至 18997.6 eV|286|1.66%|+1.66%|

模型给出的孤立原子带电 K 电离能为 17990.582 eV，低于 [NIST 表列边](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z40.html) 7.018 eV。事后检查两个能量间的 23 点，预测平均低估 35.79%。在更低的 137 点平均高估 9.98%，余下 314 点平均高估 8.99%。相反方向的误差会抵消。绝对能量、展宽和晶体响应仍待解释，禁止用该结果给每条谱添加平移。远边误差较低也不能证明近边物理已解决。

用 [NIST 中性 Zr 参考](https://www.nist.gov/pml/atomic-reference-data-electronic-structure-calculations/atomic-reference-data-electronic-7-17)另验原子数值。记录 3951 的上游读数只作为输入。两个样品共享同一光源，不能证明跨光源泛化。原始几何、样品批次、空路和传递系数缺独立证明。模型完整性、科学验收和速度均留空。

## 几何与适用条件

2022-07-12 Aichi SR BL5S1 的 [3950](https://doi.org/10.48505/nims.3950) 主臂为 20 μm 锆箔，参考材料、形状和厚度字段空。约十分钟后的 [3951](https://doi.org/10.48505/nims.3951) 主臂为 ZrO₂，参考臂明确为 20 μm 锆箔。两条均为 Si(111) 快扫透射，设备、计划和三路偏置头一致。档案由 Aichi SR 提供，许可标示 CC BY-NC-SA。

3950 只提供**候选空白参考臂**。缺少实物编号和撤箔记录，不能确认同一张箔被移到另一位置。气室气体配比未给，两次起止环电流均登记为零，没有可靠的入射通量标定。利用 3951 的 I1 作为入射条件，无法从该试验推断主样 ZrO₂ 的预测质量。纵使误差很小，也仍需独立空路和实测箔面密度。

## 冻结预测

每个原生观测角用一级布拉格公式换算，取 d = 3.13553 Å。传递项 B 是 3950 中 I2/I1 对实测能量的分段线性内插。给定 3951 的上游读数，以法向入射、窄通带、共同线性响应为假设，预测

\[
\widehat I_{2,i}=I_{1,i} B(E_i)
\exp\left[-\frac{N_A\rho d_{\rm foil}}{M}
\,10^{-18}\left(\sigma_K(E_i)+\sum_{a\ne K}\sigma_a(E_i)\right)\right].
\]

截面单位 Mb，箔厚 0.002 cm，[密度](https://physics.nist.gov/PhysRefData/XrayMassCoef/tab1.html) 6.506 g/cm³，[摩尔质量](https://ciaaw.org/zirconium.htm) 91.222 g/mol。这里假设的空路传递能消去部分探测器响应。在有限带宽下，各路透射要先在能量上积分再相除，主样与箔的边相近时这一近似尤其需要检验。

沿用[中性原子势与相对论电偶极算法](spinor.md)。Zr 采用球平均 [Kr] 4d²5s²。K 通道逐点直算。其余各占据子壳的阈值取中性本征值的负值，求和后分别在两段内插。全壳仅指已占据的原子子壳，不包含晶格散射、芯空穴终态势、多体震激、非偶极跃迁、仪器带宽和杂散光。

在不使用目标数据的理论验算中，移去 1s 电子的总能差在 2400、4800 区间分别为 17990.7308、17990.6195 eV。二阶 Richardson 外推得到 17990.5824 eV。该阈值比 [NIST 表列边](https://physics.nist.gov/PhysRefData/XrayMassCoef/ElemTab/z40.html) 低约 7.02 eV，保留此差异。表列值仅用于固定两个评分窗口。非 K 插值对 11 个核验点的最大相对差均小于 10⁻¹¹，该数只衡量同模型的数值插值。

## 可复核的两阶段记录

从 XAS 根目录，在固定程序版本与依赖环境下执行。以下示例中的 private 是仓库外已有的本地目录。逐点包与曲线文件均不应发布。

```python
from pathlib import Path
from experiments.zirconium import canonical, predict

root = Path("../../..")
private = Path("../../studies/atlas")
packet, summary = predict(root)
with (private / "zr-predictions.json").open("xb") as f:
    f.write(canonical(packet))
print(canonical(summary).decode("utf-8"))
```

先将公开摘要与代码版本独立归档。摘要的 packet_sha256 针对完整 UTF-8 规范 JSON 字节串，不加结尾换行。程序只解析 3951 的零起始第 1、4 列。文本文件各通道共用一行，列隔离约束程序传给模型的数据，不等于物理隔离存储。预测阶段不对目标全文计算摘要。

开封由主研究者另行执行，archived_summary 必须来自之前的归档。不要用现算的包摘要充当归档凭据。以下片段承接上面的路径和函数导入。

```python
import json
from experiments.zirconium import reveal

archived_summary = json.loads(Path("results/zr-prediction.json").read_bytes())
packet = json.loads((private / "zr-predictions.json").read_bytes())
result = reveal(root, packet, expected_sha256=archived_summary["packet_sha256"],
                local_points=private / "zr-revealed-curves.json")
print(canonical(result).decode("utf-8"))
```

开封入口先验证归档摘要、源头、预测输入指纹和能点顺序，再核对 3951 既有整文件指纹并解析 I2。全程不重新求解原子或调整参数。可以省略 local_points。指定时，仅向仓库外不存在的文件写入两个窗口的本地曲线，分别含零起始行号、能量、预测 I2 和观测 I2。平台公开记录只取返回的汇总。程序本身不能保证归档时间或限制有本地权限者的访问次数。

在 [17947.6, 18097.6) eV 与 [18897.6, 18997.6) eV 分别报告点数和 \(\delta_i=\widehat I_{2,i}/I_{2,i}-1\) 的均值、绝对值均值。输出为比例，百分数展示需乘 100。CI 采用合成记录执行 `python3 -B -m unittest discover -s tests -p test_zirconium.py`，检验截面单位、列隔离、窗口、指纹、统计和禁止外推等约束，无需实测目标。
