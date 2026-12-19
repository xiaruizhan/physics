# Aichi SR 三相 TiO₂ 的采集几何与能量轴

**可用结论**　三个有明确供应商型号的透射样品均可还原到原生观测角与已扣偏置的三路读数。每个型号只有一次采集。三次采集都能提供近边谱形检验，不能单凭这些数据标定纯相绝对吸收、同片重测方差或光源漂移。本轮没有选择结构、拟合理论谱或修改能量零点。

## 物相依据与资料边界

[Aichi SR 参照样清单第 4 页](https://www.aichisr.jp/content/files/BL5S1/HX-XAFS_reference_sample_list.pdf#page=4)、[原料厂商 SDS 第 1 页](https://www.kojundo.co.jp/dcms_media/other/TIO01GAEG.pdf#page=1) 与 NIMS 档案的型号和相别一致。三个压片均于 2020-05-26 制备，档案标称厚度 0.5 mm、25 ℃。标签不依赖本轮 XAS 谱形匹配。缺少批次号与同批 XRD，无法断定相纯度或测量时的结构。

| NIMS 的 Aichi SR 档案 | 供应商型号 | 采集日 | 近边实测与指令能差中位值 | 近边步长中位值 |
|---|---|---|---:|---:|
| [锐钛矿](https://doi.org/10.48505/nims.3936) | TIO17PB | 2022-09-16 | −0.24666 eV | 0.26025 eV |
| [金红石](https://doi.org/10.48505/nims.3938) | TIO14PB | 2021-10-13 | −0.13866 eV | 0.26068 eV |
| [板钛矿](https://doi.org/10.48505/nims.3937) | TIO19PB | 2021-10-13 | −0.14030 eV | 0.26056 eV |

[清单第 2 页](https://www.aichisr.jp/content/files/BL5S1/HX-XAFS_reference_sample_list.pdf#page=2) 说明此类压片加入不定比例的氮化硼，并提示长期存放后不保证化学态与结构。各片 BN 比例和面密度没有记录。第 4 页另列的 5 μm Ti 箔制于 2023 年。本轮使用各自 2021 或 2022 年采集元数据声明的 3 μm Ti 参比，无法证明三次是同一片箔。

每个档案只读取本地 9809 数据、metadata.json、primary.tsv 和 source_api.json。核对 12 个 SHA-256，按存档 API 文件名复核三组共 9 个对象的字节数和原登记 MD5，再交叉检查 DOI、标题、型号、日期、通道顺序和处理状态。摘要检查约束本地快照的一致性，不能证明档案记录的样品物相或独立测量结果。Aichi SR 源档案标示 CC BY-NC-SA，仓库只保存脚本和统计摘要。

## 角度、时序和采集偏差

BL5S1 采用 Si(111) 双晶单色器、Quick XAFS。[束线组的 9809 说明](https://titan.nusr.nagoya-u.ac.jp/dokuwiki/doku.php?id=tabuchi%3A9809format) 将 Angle(c) 定义为指令角，Angle(o) 定义为编码器实测角，时间为该点积分时间。两角在元数据都标为 Uncalibrated。按一级布拉格定律，以文件声明的晶面间距换算实测角

\[
 E_i=\frac{hc}{2d\sin(\pi\theta_{o,i}/180)},\qquad
 d=3.13553\ \text{Å},\quad hc=12398.41984332\ \text{eV·Å}.
\]

指令角同式另算。近边固定为 4936–4996 eV。每条实测能轴严格递增，反算角度最大误差约 1.1 × 10⁻¹⁴ 度。误把晶面角乘二，近边误差最大约 2276 eV。反算只能检验数学一致性。记录中 Cu 预边标称点 12.7183° 对应 8980.108–8980.110 eV，按上述常数复算为 8980.31058 eV。仅有记录文字，无对应 Cu 读数或完整标定函数。这一约 0.20 eV 的不一致不能直接移植到 Ti 边。

按 [XafsM2 使用说明的 QXAFS 部分](https://titan.nusr.nagoya-u.ac.jp/dokuwiki/lib/exe/fetch.php?media=tabuchi%3Aprog%3Axafsm2-2014.pdf)，快速扫描接近等角度采样。实际步长跨全能区为 0.218–0.411 eV，不能用表头 0.30 eV 重建。三条计划均写 4634 点和 0.02 秒，实际行数与表头 Points 均为 4632，不能断言丢失了指定两行。三条记录的首两行各有一对完全相同的三通道读数，角度不同，保留全行，避免把重复读数解释为独立重测。

| 压片 | 每行积分 | 积分合计 | 记录起止间隔 | 间隔减积分 |
|---|---:|---:|---:|---:|
| 锐钛矿 | 23.4 ms | 108.3888 s | 124.175 s | 15.7862 s |
| 金红石 | 23.3 ms | 107.9256 s | 123.862 s | 15.9364 s |
| 板钛矿 | 23.3 ms | 107.9256 s | 123.779 s | 15.8534 s |

间隔减积分可能包含运动、同步或准备时间。记录没有逐项解释，无法从差值推算探测器死时间。

## 从理论截面到电离室读数

按透射模式、列映射及参比声明，采用 I0 → 压片 → I1 → Ti 箔 → I2(Ref) 的串联几何。三路为电离室、电流放大、压频转换和积分计数。元数据中后两路探测器名称均写 IC1，故按数据列与 V/F 编号 0、1、2 区分。硬件名称未唯一确定每台实物。通道标为 processed 和 Offset subtracted。全部实测行都有正读数，同步积分时间在比值中相消。直接使用的两个量为

\[
 y_s=\ln(C_0/C_1),\qquad y_f=\ln(C_1/C_2).
\]

若按表头每秒偏置乘积分时间重复扣除，三次中观测到的最大绝对变化分别达到 0.000510 和 0.018261。代码仅在负对照中作此处理。三片分别有 1205、867、1527 行样品对数比为负。没有裁剪、再扣偏置、强制正值或按光子计数估算泊松误差。

为后续正演，可将面密度与质量衰减系数组成压片光学厚度
\(\tau_s(E)=m_{\rm TiO_2}\kappa_{\rm TiO_2}(E)+m_{\rm BN}\kappa_{\rm BN}(E)\)，其中 \(m\) 为单位面积质量。令 \(W_i(E)\) 表示该积分窗内源谱与单色器带宽的联合权重，\(G_j(E)\) 包含增益和沿途其他传输。在近似线性响应、已扣偏置条件下，最小观测模型为

\[
 \mathbb E C_{ji}=t_i\int dE\,W_i(E)G_j(E)
 \exp[-\mathbf 1_{j\ge1}\tau_s(E)-\mathbf 1_{j=2}\tau_f(E)].
\]

因此先在读数域积分，再取对数比。未知增益和压片配比限制绝对幅值，有限带宽使下游参比一般仍受上游样品影响。两个对数比共用 I1，误差有协方差。这里给出观测方程，尚未识别各因子。

## 固定窗口的 Ti 箔一致性检验

在 4936–4996 eV 按 0.5 eV 线性内插 121 点，不外推、不移峰。对两条参比对数比之差 \(d_i\)，计算均值、平均绝对差及 \(\sqrt{\sum_i(d_i-\bar d)^2/121}\)。去均值只用于区分常量与形状贡献，原始输入保持不变。

| 首片减次片 | 采集日 | 均值 | 平均绝对差 | 去均值 RMS |
|---|---|---:|---:|---:|
| 锐钛矿减金红石 | 跨日 | 0.02742 | 0.07046 | 0.07071 |
| 锐钛矿减板钛矿 | 跨日 | 0.06270 | 0.06327 | 0.02145 |
| 金红石减板钛矿 | 同日 | 0.03528 | 0.03624 | 0.05402 |

同日一对的去均值 RMS 落在两对跨日比较之间。三对共用样品，且日期与型号混杂。数据无法分离光源漂移、样品、仪器与参比状态，不能将这些差值用作模型误差下限。

## 复算

从 XAS 目录运行，参数指向含有源数据目录的根目录。

```sh
python3 -B -m experiments.aichi_ti --atlas-root ../../.. --output results/aichi_ti.json
python3 -B -m experiments.aichi_ti --verify results/aichi_ti.json
python3 -B -m unittest discover -s tests -p test_aichi_ti.py -v
```

第一条读取固定档案并生成汇总。后两条可在无原件的 CI 中核对公开汇总与合成例，不能代替原件复算。后续本地读取示例

```python
from pathlib import Path
from experiments.aichi_ti import load_scan

scan = load_scan(Path("../../.."), "anatase")  # 或 rutile、brookite
energy, incident, transmitted = scan.energy_eV, scan.i0, scan.it
```

另有 scan.iref、scan.dwell_s、scan.command_eV、scan.mu、scan.foil_mu。两个 mu 字段均为无量纲对数读数比。原生行只留在内存。
