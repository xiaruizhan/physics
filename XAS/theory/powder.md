# 一份 TiO₂ 粉末衍射记录能约束哪些候选结构

**主判据支持金红石型晶格，但无法据此给两份 XAS 标注结构真值。** 该候选匹配 16 个实测峰中的 15 个，已匹配峰的平均绝对相对偏差为 0.067%。它无法解释 11.25° 的峰。把相对容差从 1.5% 放宽到 3% 后，几何分数领先者变成锐钛矿型。这里的误差只统计已匹配峰，不涵盖多报、漏报、谱强度或结构置信度。

## 一份衍射文件与两份 XAS 的关系

加拿大光源 CLS 的两份 Ti K 边金红石记录 `51p87x`、`6dulk2` 在 XDI 头的 `PXRD::` 字段给出同一个[衍射图链接](https://xasdb.lightsource.ca/load_pxrd?file=%2FTi%2FIDEAS%2FRutile%2FRutile_PXRD%2FRutile.csv)。[查看器脚本](https://xasdb.lightsource.ca/js/pxrd.js)使用的[原始数据文件](https://xasdb.lightsource.ca/get_pxrd_data?file=%2FTi%2FIDEAS%2FRutile%2FRutile_PXRD%2FRutile.csv)注明 TiO₂、Reid J.、Canadian Light Source、CMCF-BM 和 [CC BY 4.0](https://creativecommons.org/licenses/by/4.0/)。本地文件未经改写，派生结果只包含筛峰、几何比较和来源摘要。取回日为 2026-12-19，SHA256 为 `376b9975ab3a375607f87c47aa644a9edd6cb5269f753cd30f183fc0655e0444`。

XAS 记录署名 Peter Blanchard、Miranda Vu、Joel Reid、Erika Bergen、Jeff Warner，来自 IDEAS 荧光测量。关联数据集为 [Spasyuk 等，Canadian Light Source XAS Database Data，2025](https://doi.org/10.20383/103.01329)。数据库见 [CLS 数据与引用说明](https://www.lightsource.ca/science/xas-database.php)和 [Spasyuk，XASDB，2025 预印本](https://doi.org/10.48550/arXiv.2509.13566)。该 DOI 来自 XDI，CSV 未单列 DOI。两份 XAS 共享这一份 PXRD 证据，衍射文件缺少与 XAS 对应的样品批号、分装编号和采集时间。另两份 CLS 锐钛矿记录 `l816ae`、`lfuo17` 的 XDI 未提供同类链接。不能把这份衍射记录外推给它们。

结构来自 [Materials Project](https://doi.org/10.1063/1.4812323) 2026-08-18 的本地公开数据快照。两份 XAS 的 Atlas 候选列表相同，九个 ID 均有完整结构。这里直接读取晶格和原子分数坐标，不依赖各候选是否有 XANES 谱。`mp-aaacqjsh` 有结构、缺对应计算谱，仍进入本比较。空间群符号只供解释，不作为给分依据。快照与每个结构的指纹在[结果摘要](../results/powder.json)中。

## 如何比较

[计算前方案](../docs/superpowers/plans/2026-12-19-powder.md)记录了探索阶段看过的峰及附列参考棒。九组结构的衍射位置与得分在方案固定后才计算。本次是回顾性诊断，无法替代盲测。

1. **数据。** 文件名以 `.csv` 结尾，正文用制表符分隔。仅取前两列 2θ、Intensity，完全忽略第三、四列 Rietveld 数值和其中的错误标记。删除尾端三行零填充后保留 3,595 个点，范围 2.00° 到 37.98°，常规间隔 0.01°。17.58°、30.82°、32.19°、37.66° 缺点保留，不插值。表头 `Beamline.wavelength` 写为 0.68920，未明示单位。本次按 Å 解释，2θ 按度解释，未调整波长、角度零点或晶格。
2. **实测峰。** 用 [SciPy find_peaks](https://docs.scipy.org/doc/scipy/reference/generated/scipy.signal.find_peaks.html) 从原始强度找局部极大值。峰突出度至少为最大原始读数的 3%，最小峰距 7 个采样点。该阈值只控制几何核查中哪些峰参与统计，不代表仪器分辨率。
3. **倒易晶格与消光。** 晶格矩阵 $A$ 的每行是一条实空间基矢。对非零 Miller 行向量 $h$ 计算 $q=\|h A^{-T}\|=1/d=2\sin(\theta)/\lambda$，不含 $2\pi$ 因子。由 $|h_i|\leq q_\mathrm{max}\|a_i\|$ 穷举角窗内反射，每对 $\pm h$ 只计一次。按元素计算

$$
S_s(h)=\frac{1}{N_s}\sum_{j\in s}\exp(2\pi i h x_j^T).
$$

仅当 Ti 与 O 的 $|S_s|$ 都不超过 $10^{-5}$ 才删除。该规则覆盖原子位置实际满足的平移、滑移和螺旋对称消光，也会删去部分基组恰好相消的线。弛豫坐标可能偏离理想对称性，使极弱线保留下来。这里没有按名义空间群强制对称化，也没有计算散射因子、消光强度或织构。参见 IUCr 的[结构因子](https://dictionary.iucr.org/Structure_factor)及[系统消光](https://dictionary.iucr.org/Systematic_absences)定义。按 2θ 从小到大，对距本组首条线不超过 0.02° 的反射取算术平均形成一条计算环，不连续串联合并。

4. **一对一匹配。** 允许 $|q_\mathrm{calc}/q_\mathrm{obs}-1|\leq 1.5\%$。用[线性指派](https://docs.scipy.org/doc/scipy/reference/generated/scipy.optimize.linear_sum_assignment.html)先最大化配对数 $M$，再最小化绝对相对偏差之和。每峰至多使用一次。分数 $F_1=2M/(N_\mathrm{obs}+N_\mathrm{calc})$ 使多报计算环也有代价，避免大晶胞仅靠密集峰列获胜。它也会误罚不可见弱线，使预测环少的结构占优。该量无概率或相含量含义。

## 主结果

全部候选共享 16 个实测峰。表中“消光”指枚举的 Friedel 对中因分元素相位相消而移除的数量。“偏差”只统计配对峰的平均绝对相对 $q$ 误差。“邻线”是距 11.25° 对应 $q$ 最近的计算环角度，与最终一对一分配分开。

| 结构 ID | 空间群 | 原子数 | 消光 / 枚举 | 计算环 | 匹配峰 | 偏差 | F₁ | 邻线 |
|---|---|---:|---:|---:|---:|---:|---:|---:|
| mp-aaaaadyf | P4₂/mnm | 12 | 3/216 | 43 | 15 | 0.067% | 0.508 | 12.163° |
| mp-aaaaaapa | I4₁/amd | 6 | 36/122 | 19 | 7 | 0.680% | 0.400 | 11.236° |
| mp-aaaaacdj | Pbcn | 12 | 49/219 | 55 | 14 | 0.590% | 0.394 | 11.272° |
| mp-aaaaanov | Pnma | 12 | 29/244 | 72 | 12 | 0.428% | 0.273 | 11.646° |
| mp-aaaaaaqo | P2₁/c | 12 | 17/210 | 95 | 13 | 0.327% | 0.234 | 11.373° |
| mp-aaaaacsu | Pbca | 24 | 85/453 | 107 | 14 | 0.321% | 0.228 | 11.248° |
| mp-aaabfnyk | C2/m | 12 | 0/257 | 144 | 15 | 0.153% | 0.188 | 11.023° |
| mp-aaablhxo | Cmm2 | 12 | 0/670 | 188 | 15 | 0.357% | 0.147 | 11.340° |
| mp-aaacqjsh | Pnma | 48 | 58/986 | 254 | 16 | 0.290% | 0.119 | 11.342° |

最大晶胞候选只要按命中数评估即可达到 16/16，其余 238 条计算环却找不到独立实测峰。金红石型存在相反的限制，43 条计算环只有 15 条被配对。其余 28 条需要进一步区分不可见弱线、坐标微扰和真正不相容的预测。

11.25° 在三组突出度下均被检出，按上述波长对应 $d\approx 3.516$ Å。金红石型最近环的相对偏差约 8.09%。包括锐钛矿型和板钛矿型在内有六个候选满足 1.5% 的局部容差。单峰相符不能鉴定少量第二相。

## 阈值敏感性

单元格为领先的晶格类型及 F₁。每列变更匹配容差，每行变更突出度。格点共用同一文件，不构成九次独立实验。

| 突出度 | 实测峰数 | 容差 0.5% | 容差 1.5% | 容差 3% |
|---|---:|---:|---:|---:|
| 1% | 23 | 金红石 0.606 | 金红石 0.606 | 锐钛矿 0.810 |
| 3% | 16 | 金红石 0.508 | 金红石 0.508 | 锐钛矿 0.686 |
| 5% | 13 | 金红石 0.429 | 金红石 0.429 | 锐钛矿 0.625 |

**下一项有判别力的证据**是同一批次、分装可追溯的样品衍射记录，连同标准样的角度校准、仪器响应、空白和重复测量。之后可预先固定原子散射因子、强度模型和检测限，检验 11.25° 附近的候选第二相能否同时解释其余预期强峰。当前保持 `assignment=null`，不向 XAS 提供相标签，不参与材料排名。

## 复算

在 XAS 目录运行。`--atlas-root` 指向含 `.cache/canonical_xas` 的本地数据根目录，`--csv` 指向原始字节未改变的 CLS 文件。校验快照时以材料 ID 定位，按键排序、无额外空格的结构 JSON 计算 SHA256。公开库只保留派生摘要和代码。独立运行者若拿不到该版快照，可以运行合成测试和离线一致性核验，无法仅凭摘要复原本轮原始比较。

```sh
python3 -B -m unittest discover -s tests -p test_powder.py -v
python3 -B -m experiments.powder_check --atlas-root ../../.. \
    --csv ../../studies/atlas/pxrd/Rutile.csv | cmp - results/powder.json
```

[核查代码](../src/powder.py)及[运行入口](../experiments/powder_check.py)提供 `run(atlas_root, csv_path)` 与 `verify(data)`。后者只检查摘要内部关系。[合成反例](../tests/test_powder.py)覆盖元素消光、超胞、非正交晶胞、原点平移、重复配对、贪心误配、错波长和参考列污染。
