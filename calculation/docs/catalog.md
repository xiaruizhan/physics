# 任务、方法与证据

[任务地图](https://xiaruizhan.github.io/physics/calculation/#tasks) · [方法库](https://xiaruizhan.github.io/physics/calculation/#methods) · [工作台](workbench.md) · [贡献方式](../CONTRIBUTING.md)

检索时选择方法、材料体系和物理量。方法是被比较的方案，固定题目还要约定相、结构、吸收边、样品条件、输入、参考值、允许的预处理与资源预算。三维标签通过检索、明细和矩阵切片联动。矩阵只覆盖有候选标注的参考子集，全库查询独立于矩阵。空白表示未登记关联。任务目录列出已编写协议与待设计的问题。

- [全量名义式索引](../catalog/index/manifest.json)按组成、吸收元素和吸收边聚合，可在[材料库](https://xiaruizhan.github.io/physics/calculation/#materials)或用 `python3 -B tools/atlas_index.py --formula FeO` 检索。与实验谱存在同名交集不能作为实验对齐的证据。详见[范围](data.md)。
- [体系](../catalog/systems.json) 是 286 组公称化学式与吸收元素。未携带原始实验、私有样品标识或晶体真值。网站另列文献位点、校准箔、分子、混相与 L 边示例。同名材料不保证相同晶相、氧化态或样品批次。
- [方法目录](../catalog/methods.json) 包括物理求解器、多体方法、代理模型、分析和校准工具。每项给出来源、输入和局限。粗粒度分类只用于筛选，待评测的关联需人工确认适用性。分析工具与机器学习模型不能顶替第一性计算结果。
- [物理量](../catalog/observables.json) 定义建议的评分量和必要的控制条件。只有通过实验对照的已复算开发记录产生开发分数。已测样本、候选标签和文献对照分别统计。

## Ti K 边文献对照

[Meng 等，Physical Review Materials 8, 013801](https://doi.org/10.1103/PhysRevMaterials.8.013801) 的 [表 V 和式 12](https://tsapps.nist.gov/publication/get_pdf.cfm?pub_id=935456#page=15) 提供 10 种晶体、13 个吸收位点、3 组程序对和两种计算设置的 78 个对照值。[数据文件](../catalog/ti.json) 每对依次存储独立粒子与考虑相互作用下的 s = log₁₀(1 − ρ)。网站可切换到 ρ = 1 − 10ˢ。原文对数有舍入，程序间相关度不代表与实验的偏差。没有从这些值推造程序名次、实验分或运行时间。

## 架构与模块

[计算图](https://xiaruizhan.github.io/physics/calculation/#architectures) 以实际依赖为准。拖动只改布局，更改依赖请进入「设计新架构」。模块排行固定其他组件与材料，将相应进程耗时逐轮相加后取中位数。模块中位数之和通常不同于整链中位数。只有同物理的多重散射求解器才比较对加速 LU 的最大谱差。修改物理时改看整谱误差和实验特征。
