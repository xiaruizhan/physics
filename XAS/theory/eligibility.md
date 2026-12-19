# 哪些 Fe K 边记录可以进入结构候选比较

**最重要的反例来自堇青石。** 目录给它列出三种纯铁结构，三条模拟都存在，和铁箔拥有相同的候选清单。[BMM 原件](https://raw.githubusercontent.com/NSLS2/bmm-standards/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe/Fe-Cordierite.xdi) 的 `Sample.name` 却写着 `(Mg,Fe)2Al3(Si5AlO18)`。若仍强迫算法选出最接近的纯铁相，即使光谱计算完美，识别任务也已设错。

本次重读[已用于参考臂研究的 BMM Fe 目录](https://github.com/NSLS2/bmm-standards/tree/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe)中 38 个原始 XDI，与 Atlas 中对应的 BMM 和 [XASDB](https://www.lightsource.ca/science/xas-database.php) 条目及归档的 Fe K 理论谱对照。评估只涉及来源、化学组成与可用性，没有比较实验与理论的形状。反例在制定筛查条件时已知，结果属于回顾性开发检验。

## 结果

76 条目录记录合为 38 个采集组。34 份原件写有铁箔参比，另外 4 份不能仅凭 `irefer` 字段认定其参比身份。全部 42 个不同候选 ID 中，15 个能以材料、吸收元素、边和谱种精确定位到有效的归档模拟。**37 个采集组拒绝进入当前多候选比较，只有铁箔可继续检索，0 个获得独立结构确认。** 这组实验只检验拒绝逻辑，不能估计方法的真实识别率。

| XASDB 键 | BMM 标称组成 | 目录组成 | 可用模拟 / 列出候选 | 处理 |
|---|---|---|---:|---|
| `canada:Fe_idkzt2nx` | (Mg,Fe)₂Al₃(Si₅AlO₁₈) | Fe | 3 / 3 | 混占位且元素缺失，拒绝纯铁候选 |
| `canada:Fe_idat4q0j` | Fe foil | Fe | 3 / 3 | 可比较三个候选，不确定实物结构 |
| `canada:Fe_idiwwqca` | [α-FeOOH](https://raw.githubusercontent.com/NSLS2/bmm-standards/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe/Fe-Goethite.xdi) | FeO₂ | 0 / 4 | 氢丢失，当前列表无模拟 |
| `canada:Fe_idj58orc` | [γ-FeOOH](https://raw.githubusercontent.com/NSLS2/bmm-standards/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe/Fe-Lepidocrocite.xdi) | FeO₂ | 0 / 4 | 同一错误候选集 |
| `canada:Fe_idqz1fvm` | [FeOOH](https://raw.githubusercontent.com/NSLS2/bmm-standards/7f5728eb2b59d98305e41a908d0791b0baeab869/Data/Fe/Fe-Ferrihydrite.xdi) | FeO₂ | 0 / 4 | 成分不相容，且原件简式不能证明水合度 |
| `canada:Fe_ide6dm0d` | Mg₂FeBO₅ | MgFeBO | 0 / 0 | 元素集合相同，化学计量不同 |
| `canada:Fe_idm57nnr` | α-Fe₂O₃ | Fe₂O₃ | 0 / 7 | 原有 ID 缺模拟，不能直接改用另一个 ID |
| `canada:Fe_idim49d6` | Fe₃O₄ | Fe₃O₄ | 3 / 6 | 缺失一半候选，限制强制排名 |

20 组上下游所列元素集合冲突，其中 16 组目录未列上游简式中的氢。9 组含可变位点，1 组元素相同但比例不符，14 组无候选，13 组已有候选清单但缺模拟。各原因可叠加。原式不含 Fe 的两种矿物可能存在未注明的替位或微量 Fe，不能靠吸收边的存在推导宿主相。

## 筛查与防泄漏

1. 只访问已开封的 BMM Fe 原件和固定版 Atlas 元数据。将 XDI 头 `Scan.uid`、`Sample.name`、参比、列名和全文件 SHA-256 逐一核对。按同一顺序把能量、入射和透射通道转为小端 float64，与列语义一起取摘要，匹配到同日期、同设施、同元素、同边、同行数的 XASDB 条目。XASDB 无原始 UID 时，指纹匹配用于保守合组，不凭它推断所有元数据完全相同。本轮没有重读 XASDB 的实验信号。FeO 的四列逐点追溯另见[既有核查](../results/provenance.json)。
2. 同一 UID 或相同信号指纹的条目传递合并。空标识彼此独立。此快照严格要求一个 BMM 原件对应一个目录别名，有歧义时终止复算。后续分割还要按同一实物、批次、派生链和测量时段分组。仅靠指纹无法发现重采样和截窗产生的近重复。
3. [通用成分检查](../src/eligibility.py)用精确分数归约元素比，处理普通括号、显式水合物、价数括注与常见相名前缀。保留原始标签。前缀只在比较计量比时删除。逗号表示混占位线索，拒绝自行假设占位比例。形式不明确的简式、无法解析的水合数量及非整数缺位变量均保留为未知。该文法不承担通用矿物学分析。两侧简式一致也无法证明组成、纯度或相别。
4. [复算程序](../experiments/eligibility_check.py)只按原列表精确查找 Fe K XANES。验证归档分片 CRC、任务标识、元素、边、化学式、能轴单调与数值有限性，检查同谱指纹重复。要求列表非空、全部可用、成分相容且至少有两条不同模拟才准进入比较。单候选仍可单独参与正向计算，不能检验多候选区分能力。即便通过也没有实物独立证据，`assignment` 永远为空。
5. 另按成分检查本机模拟索引，FeHO₂ 有 12 项、Fe₂O₃ 有 5 项、Fe₃O₄ 有 7 项、Fe 有 4 项。这是索引数，不是新增通过的模拟数。候选扩展必须另立版本，先检查真实坐标、吸收位点和相别，再冻结候选范围与拒识规则。若对未知成分开展反演，`source_formula`、`catalog_formula`、文件名、相别、链接、UID 映射及本报告都只交评估者，算法只接收任务明示的条件，所有未知样品使用相同的事先冻结候选库。若已知成分，应单独定义给定成分的物相识别任务。

建议在已有开发组里先测试整类候选缺失时能否拒识。确认分组、匿名化和程序要求后，另用不同批次、有独立化学分析和 XRD 的样品评价覆盖率、被接受样品中的误识率和未知类误接纳率。参考臂单位或零点只可从独立标定记录确定，不用目标相名、目标峰位或理论匹配结果校正。

## 复核

[公开摘要](../results/eligibility.json)仅含标识、指纹、成分、候选状态和拒绝原因。`counts.decisions` 给出两类状态，`scans[].assessment` 列出每条记录缺失的元素、模拟和不兼容候选。`screen_only` 表示可继续比对，`abstain` 表示当前候选不足。摘要校验重算分组、组成判据和结果汇总，并检查独立于判决的输入快照指纹。完整核验还需持有固定版 BMM 原档、Atlas 本地清单和 MP 归档。

```sh
python3 -B -m unittest discover -s tests -p 'test_eligibility.py'
python3 -B -m experiments.eligibility_check --atlas-root ../../.. --index ../../studies/atlas/records.jsonl
```
