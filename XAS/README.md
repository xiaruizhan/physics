# XAS　从电子响应到探测器读数

研究者 **xiaruizhan**　·　执行与复算辅助 **Codex**　·　开发阶段

目标是在独立确认的材料上，由原子结构与采集条件预测原生能点的实验通道，在相同精度与硬件下达到经典程序 **100× 端到端加速**。当前没有材料通过这两项联合验收。保留完整自主实现的方向，FEFF、FDMNES 等作为独立参照。代码、数值检验和计算记录都与[既有开发榜单](../calculation/docs/protocol.md)隔离。

[物理路线与先例](theory/review.md) · [可检索文献和源码](theory/sources.json) · [研究阶段](docs/superpowers/plans/2026-12-19-xas.md) · [原始信号和百倍协议](docs/superpowers/plans/2026-12-19-raw.md) · [铌箔假设](docs/superpowers/plans/2026-12-19-niobium.md)

## 金属箔的原生读数预测

以晶体几何、核电荷、测量角和光路为输入，预测 Photon Factory 铌主样透射臂及爱知铌、锆参考臂。共六次开发扫描、2,608 个原生能点。计分为各扫描逐行等权的平均绝对相对误差。下表中两层邻居固定取第 12 阶。最后一列采用同一团簇和动量选阶，与同阶中性宿主比较。**没有逐谱移动能轴、拟合强度、厚度或展宽。**

|光路|原子基线|金属势单中心|两层邻居|局域全孔与 4d 补偿|
|---|---:|---:|---:|---:|
|PF · Nb 主样|7.00%|6.21%|6.24%|8.49%|
|爱知 · Nb 参考箔，四次范围|11.88–12.02%|10.28–10.37%|9.98–10.17%|12.83–13.07%|
|爱知 · Zr 参考箔|11.21%|9.36%|10.01%|13.68%|

在铌主样上，从孤立原子电离能到标称边这 30 行，模型误差由 41.95% 降到 4.18%。同一次计算的 285 行边后误差由 2.68% 升到 5.09%。关闭邻居散射后，主样和锆参考的全窗误差反而更低。当前还无法从整体改善推断具体物理机制正确。[逐次对照与收敛](theory/resolved.md) · [固定边界的芯空穴反例](theory/absorber.md)

PF 使用另一片有吸收的锆箔作传递参照，读数单位与偏置状态待核。爱知为已扣偏置计数，空路身份还需核实，四次 Nb 扫描不能当四种独立材料。上游氧化物不在本次预测内。所有新增结果均使用已开封扫描，未由独立实验确认晶型和仪器误差上限。[光路及通带检验](theory/beam_check.md)

### 代码与独立对照

- [原子旋量](theory/rel_atom.md) → [嵌入晶格](theory/crystal.md) → [角动量与对称性](theory/angular_check.md) → [局域替换](theory/central_site.md) → [实验读数](experiments/absorber_check.py)。中间量包含绝对跃迁强度、相移、透射与原始能点预测。
- [同电荷 Kα 双线](theory/core_lines.md)在六元素上重算 108 个自洽状态，区分绝对能量偏差和分裂偏差。[中性补偿检验](theory/promotion.md)另查不同占据对阈值的影响。
- [自研投影求解器](theory/projected_shell.md)对同阶自研旧版的三组成对冷启动中位比为 **3.61×**，峰值驻留内存中位数从 318.0 MB 升至 620.5 MB。[单独的孤立原子实现](theory/fast_pf.md)十组耗时中位数之比为 1.82×。两项不可相乘。[FEFF10 与 FDMNES 实跑](theory/classic.md)仅有部分计时，能量基准也不同。对经典程序的端到端倍率尚未确定。
- [Fe 样品归属](theory/eligibility.md)对照 38 组原始 XDI。37 组拒绝现有候选列表，一组仅允许比较，确认结构数为零。

## 先前实验和数值对照

|研究问题|本轮观测和局限|证据|
|---|---|---|
|能否在另一光源预测主样透射|Photon Factory BL-9C 的铌箔。先封存 428 点，用另一张锆箔约束仪器。平均绝对相对误差 7.00%，其中 30 点平均低估 41.95%。增益、有效通带、厚度和原生读数单位仍待独立核实|[主样与跨站检验](theory/pf.md) · [预测摘要](results/pf-prediction.json) · [开封](results/pf-reveal.json)|
|两条光路能否区分误差来源|爱知五次参考臂结果与两次主臂同种箔比较。若直通响应平滑，两臂差异不足以单独解释残差。共同能标和带宽未排除|[光路抵消与反例](theory/paths.md) · [近边与远边](results/paths.json)|
|换元素后能否直接预测|锆箔的 760 点预测先行封存。近边 474 点 MARE 11.21%，远边 286 点 1.66%。同一束线的条件检验，误差仍集中在开启区|[先后记录与物理](theory/zirconium.md) · [开封](results/zr-reveal.json)|
|重算各占据壳层能否改善探测器预测|四次铌参考臂近边平均绝对相对误差由初版的 34.56%–34.61% 降至 11.88%–12.02%。电离阈值和表列边之间局部低估 28%–30%。同一批已见数据，未通过验收|[自洽相对论原子](theory/rel_atom.md) · [全壳层响应和负对照](theory/spinor.md) · [逐次结果](results/spinor.json)|
|无标签结构能否由模拟锁定|543 条未配对双通道记录有至少两个不同模拟。用三处光源的 TiO₂ 做反例，八候选首选与标称相一致为 0/7 和追加 0/3。另查到一张关联衍射图，物样同一性待核对|[候选与跨站比较](theory/candidates.md) · [压片与观测](theory/aichi_ti.md) · [衍射](theory/powder.md)|
|哪些实验可追到探测器|12,213 条 XAS 记录中 3,621 条有入射和响应读数。按数值信号去重后 2,602 组。主入口同时有结构配对的 444 条都是暂定归属|[口径](theory/atlas.md) · [汇总](results/atlas.json)|
|实验和理论能轴能否混用|改用模型阈值后，旧自洽计算的 Pd 谱形 MAE 从 0.623 降至 0.035，FeO 仍有 0.206。错读列也可能看似变好。六条开发谱均不用于新算法盲评|[复核](theory/energy.md) · [全部八种实现](results/energy.json)|
|不同采集配置能否共享一条标定|BMM 参考臂同日 31 次扫描电流相对偏差中位数 0.445%，另两次 29.73% 与 4.45%。日期与模式混杂。输入为实测 Iₜ|[逐次误差](results/currents.json) · [同源扫描](results/provenance.json)|
|知道厚度能否预测计数|Aichi SR、KEK 的 12 次金属箔相关记录，观察到相同厚度标签不能保证响应相同。记录候选空白，未确定各电离室绝对增益|[观测模型](theory/foils.md) · [表格对照](results/foils.json)|
|第一套自主模型预测探测器计数准确吗|球对称中性原子的 K 分量预测 Aichi SR 铌箔参考臂。近边 MARE 约 34.6%，边前和边后反向偏离，未通过。保留原生单位和无拟合反例|[原子到计数](theory/niobium.md) · [结果](results/niobium.json)|
|物理误差来自哪里|八个中性原子的 LDA 数值验证、七种元素的芯空穴弛豫和四种原子的相对论冻结势检验。不能把不同模型间的数值相加当作材料边位|[原子](theory/atom.md) · [截面](theory/atomic_photo.md) · [弛豫](theory/relaxation.md) · [Dirac](results/dirac.json)|
|重扫读数能否共享一条预测曲线|SOLEIL LUCIA 146 组同位置重扫，首两扫荧光响应相对 RMS 差的中位数 3.878%。样品变化、剂量与仪器混杂|[分析](theory/repeats.md) · [结果](results/repeats.json)|
|芯跃迁的绝对权重是否正确|氢原子束缚态、连续态分开检验。无限区阈值截面 6.3043 Mb，81 个能点最大相对误差低于 10⁻⁹|[束缚态](theory/hydrogen.md) · [连续态](theory/continuum.md) · [截面](results/continuum.json)|
|换边界能否保持同一电子响应|半无限链与出射波解交叉核验，C++ 与 Python 独立实现。三维 FeO、Pd 真实几何的无量纲检验中，立方对称性会掩盖遗漏的耦合项|[开放边界](theory/embedding.md) · [三维反例](theory/cluster.md) · [结果](results/cluster.json)|
|一次透射能否唯一反演|合成实验中两种模型单一厚度给出同一读数，厚度加倍后光学厚度 MAE 0.201|[推导](theory/continuum.md) · [模拟](results/measurement.json)|
|可以避开完整对角化吗|氢样有限盒中，两个低态和局域复响应可用线性规模算法计算。强对照是优化三对角求解。三维材料性能尚未验收|[实现与计时范围](theory/radial.md) · [精度](results/radial.json)|

## 实现边界

1. 以多电子响应、极化与芯跃迁为起点。用非相对论单电子和严格可解问题建立首批基准。每一层注明电荷、能量基准、边界和单位。
2. 以局域源的复响应张量作为物理表示和求解器之间的接口。Python/NumPy 保留小问题的独立解，C++17 实现稳定 C ABI，先测试可替换的求解方法。数值误差与实验差异单独记账。
3. 以结构、分布与仪器响应形成从截面到电流的前向模型。允许独立标定、噪声传播、重复测量和仪器漂移检验。目标数据不能决定能移、增益、厚度或展宽。
4. 模拟辅助结构筛选须包含多解、候选集外与拒识。`src/gate.py` 只能检查提交者已核定的输入和声明，不能认证来源。保留所有未经独立证实的候选，禁止拿它们给原模拟自证。
5. 每个新分支分别记录理论假设、对照、失败条件与适用范围。验证覆盖极限解、负对照、未见材料、独立束线、真实单件和性能。缺证据时留空。每次都要尝试能区分两种机制的新测量。

## 从仓库复算

在 `XAS` 目录内执行。采用 Python 3.13、C++17 及 [requirements.txt](requirements.txt) 所列依赖。建议使用独立环境。外部参照程序与原始实验文件无需用于下列离线数值验证。

```sh
python3 -m pip install -r requirements.txt
python3 -B -m unittest discover -s tests -v
python3 -B -m experiments.verify
```

`experiments.verify` 重算数值模型，比较存档，使用派生插值片段和仓内实验谱复算旧能轴指标，核查汇总一致性。容差只用于跨实现的浮点差，物理阈值另见每个报告的 limits。CI 未重做采集、独立实验或冷启动竞赛。要复算本机径向求解时间，另运行 `python3 -B -m experiments.radial_check --timings /path/to/machine.json`，Apple Accelerate 只在具备相应库的机器上参与。

持有原档的研究者可从 `XAS` 运行以下命令。`DATA` 为含 `源数据`、`outputs` 和 `xas_atlas` 的目录，`RUN` 为旧批次 feff-20261218-210939，`LOCAL` 为独立的私有输出目录。实验目录含非公开本地路径，禁止提交行级索引。公开复算范围和需要各自取得的文件见各研究说明。

```sh
python3 -B -m experiments.atlas_check --atlas-root "$DATA" --index "$LOCAL/records.jsonl" --output "$LOCAL/atlas.json"
python3 -B -m experiments.atlas_check --verify results/atlas.json --index "$LOCAL/records.jsonl"
python3 -B -m experiments.verify --atlas-root "$DATA" --run-dir "$RUN" --index "$LOCAL/records.jsonl" --pxrd "$LOCAL/pxrd/Rutile.csv" --zr-packet "$LOCAL/zr-predictions.json" --pf-packet "$LOCAL/pf-predictions.json"
python3 -B -m experiments.currents_check --fe-directory "$BMM/Data/Fe"
```

公开检验会重算六元素发射线、原子约束占据与小规模多重散射解。提供 `--atlas-root` 后，会从原档重做光路、通带、晶格势和局域空穴等分支。各阶 1,280 个稠密理论点、外部经典程序与冷启动比较需要按[逐阶计算](theory/resolved.md)、[经典程序](theory/classic.md)、[计时](theory/projected_shell.md)另行执行。校验存档不能替代这些运行。

完整本地复算还需要 `mp-xas.zip`、MP 分片索引、候选结构缓存和 BMM 上游 XDI，见[候选档案](theory/candidates.md)。Aichi 锆箔和 PF 铌主样的原始封存包只在本机。省略 `--zr-packet` 或 `--pf-packet` 时不复算相应的封存评分。附本地原档仍会重算爱知双光路诊断。衍射原件需按[来源说明](theory/powder.md)另取，省略 `--pxrd` 时只验衍射摘要。铌模型在无私有实验文件时仍从头检验自洽原子和各占据子壳的绝对截面。

## 边界与署名

研究由 xiaruizhan 发起，Codex 辅助推导、编写与批次复算。此处不计为第三方独立审核。研究记录的作者身份与科学排名分开。主仓库不存放原始实验库、专有可执行文件和上游程序源码。

- [XASDB 作者、DOI 及 CC BY 4.0](../calculation/docs/data.md)。`fixtures/energy.json` 含三条从通道得到的归一化派生谱、原始指纹和重建评分所需的理论样点。变换见[说明](theory/energy.md)。样品 ID 6cn8xf、wdf05o、kle4ny 的作者依次为 Bruce Ravel、Matthew Newville、Morgane Desmau 与 Roman Chernikov。
- [NSLS-II BMM 标准样](https://github.com/NSLS2/bmm-standards/tree/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe)与 [NIMS 各条记录](theory/foils.md)保留各自署名与条款。公布复核脚本、统计、引用和指纹。实验读数及第三方资产不在本目录重发。
- Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project, University of Washington and SLAC National Accelerator Laboratory. All rights reserved. [FEFF notices and license](../calculation/engine/FEFF-LICENSE).
