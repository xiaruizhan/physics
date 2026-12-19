# XAS 平台复审 · 能做什么，如何证明

> 本文记录旧版设计或当时的检查结果。旧站已撤下，新的页面设计见[设计稿](site-design.md)。

对照[原十二项与十三节](design.md)和[验收设计](redesign.md)。本轮范围以 GitHub Pages 提供服务、Git 维护贡献、CI 校验与重放、外部设备运行科学软件为准。读者可直接打开以下链接。首次访问无需装软件。公开站不接收个人电脑上的计算请求，不持有账号凭据。下面的“复算”须区分重新算分、原始输出重放、从结构重新生成谱、第三方独立实验四个层级。

## 十二项决策逐项走查

|原决策|实际操作与可见证据|反例与剩余边界|
|---|---|---|
|一 共同对象|从[材料](https://xiaruizhan.github.io/physics/calculation/#materials)搜 FeO，依次查 Fe K 和 O K。带吸收边进入方法、任务和实验。由[贡献清单](https://xiaruizhan.github.io/physics/calculation/contributions.json)反查可执行组合。|不存在的 Fe L9 应明确提示。检索覆盖远大于已登记的可执行组合。|
|二 三维标签|[查任务](https://xiaruizhan.github.io/physics/calculation/#tasks/find)按算法、体系和物理量筛选，检查实验条件和基线。检索 TiO2 后在[误差图](https://xiaruizhan.github.io/physics/calculation/#overview)区分同名组。|不能凭化学式认定配对、结构或同一样品。未冻结协议的候选不计分。|
|三 继承与分支|[看谱系](https://xiaruizhan.github.io/physics/calculation/#history)与[生成分支](https://xiaruizhan.github.io/physics/calculation/#submit)，从[原题](https://xiaruizhan.github.io/physics/calculation/#reviews/item/xas-window)派生架构。原题、父版本和绑定组件保留摘要。|更换条件或父版摘要会失败。新 PR 不能在已登记版本里添加文件、改写或删掉原记录。|
|四 组合与科学合并|查看[真实四组记录](https://xiaruizhan.github.io/physics/calculation/#runs/branch-513c06266070bd148d6f)。父版、两个改动和组合共 24 次整链，保留逐轮原生预测、指标、时间和失败判据。|抽掉扫描、修改计时或冒充独立验证均不能通过相应检查。实际组合未通过。仅本地适配器或外部设备运行重计算。|
|五 计算图|在[程序图](https://xiaruizhan.github.io/physics/calculation/#software/fms/M06/FeO)看入口、调用关系、数据文件、公式、可替换边界和计时。对照[贡献图](https://xiaruizhan.github.io/physics/calculation/#reviews/item/feff-fsr/response)选组件，再[改图](https://xiaruizhan.github.io/physics/calculation/#reviews/design/feff-fsr)。|验证 128 节点、反馈停止条件、端口形状和无效环路。静态引用不能证明执行，整链提速不记入单一组件。受限第三方源码未分发。|
|六 五类投稿|[登记方法和题目](https://xiaruizhan.github.io/physics/calculation/#reviews/register)、[投组件或实现](https://xiaruizhan.github.io/physics/calculation/#reviews/prepare)、设计架构、[提交测量](https://xiaruizhan.github.io/physics/calculation/#reviews/measure)、[追踪 PR](https://xiaruizhan.github.io/physics/calculation/#reviews/pulls)。|网页和 CLI 交叉核验 ZIP。错误引用、缺测、重复字段被挡回。实际提交需要在 GitHub 开 PR。新体系与新物理量可和其他对象一起用文件申报。|
|七 双向匹配与回归|[登记目录](https://xiaruizhan.github.io/physics/calculation/#reviews/registry)双向链接新题和实现。用 [C99 与 Fortran 的独立接入试验](contract-review.md)检查新增语言、物理量、实现、修订和重放。|契约不符时拒绝自动配对。PR 重算轻量指标，不能靠声明证明底层求解器通过科学回归。|
|八 精度与效率|在[前沿](https://xiaruizhan.github.io/physics/calculation/#front)切材料、误差上限、时间预算、权重、参照和架构。打开[投稿对照](https://xiaruizhan.github.io/physics/calculation/#overview/compare)切同批耗时、峰值内存与材料。|不同环境分层，缺值留空。整体前沿可用，模块有局部对照。独立物理方法和 Agent 研发成本尚缺同条件样本，不能构造完整四榜。|
|九 现实与数值|从[谱形偏差](https://xiaruizhan.github.io/physics/calculation/#overview)进分段残差和来源，再对照[材料识别](https://xiaruizhan.github.io/physics/calculation/#overview/identify)与[实验重复性](https://xiaruizhan.github.io/physics/calculation/#research/facility-repeat)。|已平移的训练配对没有绝对能标资格。线站、批次、晶相证据不足时不能把差异归因于某一仪器或方法。|
|十 阅读与操作|[光谱工作台](https://xiaruizhan.github.io/physics/calculation/#lab)读入本地文件，切实验、理论、能轴、导数与残差。检查刷新、键盘、空筛选、错误文件、屏幕宽度和导出。|原始谱不随普通页面操作上传。仍缺多用户同屏编辑和完整交互散射路径分析。|
|十一 研究者与复用|[xiaruizhan 的档案](https://xiaruizhan.github.io/physics/calculation/#researchers/xiaruizhan/all)追到研究记录、执行者、贡献源码和失败结果。由[评审](https://xiaruizhan.github.io/physics/calculation/#reviews/item/schur-check)查看异议与缺失材料。|自验不能充当另一位复验者。尚无独立认可的名次，合成测试作者不入榜。|
|十二 独立架构与准入|[复核协议](adjudication.md)要求独立身份与六类复核、预登记实验、完整闭环、架构或物理或准确性的实质突破、逐规模预算和回归证据。|允许探索结果进入仓库，开发批次不能晋级。受信人员仍须核实签署者、实验条件、实质贡献与证据来源。|

## 十三节改进的复审结论

|章节|现有证据与下一条不能省略的检查|
|---|---|
|1 评测有效性|固定能轴开发集的八个方案都输给恒定谱。前沿上方保留警示。下一轮须在独立实验中预先冻结能量处理、有效结构扰动和指标。|
|2 系统边界|仓库保存九类对象、可公开源码及派生数据，Pages 使用同版静态索引。硬件复测和受限原始谱保留在外部设备。|
|3 计算与合并|[同批四组协议](submission-protocol.md)与[计算图源文件](../contributions/feff-fsr/manifest.json)可查。完整物理闭合和独立构建要另验。|
|4 题目定义|[全量名义式索引](data.md)与标准题、候选题分层。新题可采用向量 MAE 或人工复核。新评分公式须经受信代码评审。|
|5 实验真值|已检查配对、来源及分段残差。缺同一实物、共同校准和独立结构认证的盲测，不授予现实对齐资格。|
|6 评分准入|16 套工具的基线协议中，1 套有本地开发测量，3 套有文献参照，12 套待测。程序间对照不能替代实验。|
|7 科研引擎|保留已有投影求解器、密度迭代和实空间原型。重写整个 FEFF、FDMNES、DFT 及证明新物理优于旧假设仍是科研目标。|
|8 执行与 Agent|[机器任务](https://xiaruizhan.github.io/physics/calculation/workflows.json)、[校验器](../tools/contributions.py)与网页共享输入版本、单位和评分。CI 不自动运行陌生投稿源码。|
|9 社区|实际 PR 负责修订和代码审阅。[身份与证据审查](adjudication.md)给出驳回路径。没有真人第三方复测或跨团队试用的证据。|
|10 交互|评测、工作区、社区统一导航。可分享筛选、追到 Git 版本或返回实验上下文。浏览器自动走查不能代替研究者实用反馈。|
|11 横向题库|已做负对照、程序对照、训练集候选检索与残差定位。未完成同机多引擎、盲混相反演及系统性的温度、缺陷、磁序任务。|
|12 退出条件|有真实分支负例、已生成投稿和本机重放。第二种独立整链、跨规模复测、反演和盲验仍未达成。|
|13 复审|已复查跨语言、自动匹配、错误输入、图迭代、独立性、协议隔离、手机和离线。后续以外部贡献者能重放并质疑某次实测为验证目标。|

## 同一数字为什么不能跨页面比较

- [Atlas 分组研究](../research/records/atlas-map-177eb9f8c1.json)使用相对首峰。323 组等权的配对 MAE 为 0.1880，恒定谱为 0.1893，181 组得到改善。只看存在竞争候选的 224 个材料，首选命中率 29.0%，均匀抽取期望 17.9%。该子集恒定谱与配对之差为 −0.00528，材料重采样 95% 区间为 [−0.03425, 0.02137]。不能据此宣称显著改善。
- [固定窗口](protocol.md)用两个体系的六条扫描，不做逐谱最优平移。时间只在同机器同轮次比较。另一批[组件对照](contributions.md)中，Schur 与加速 LU 的平均误差约为 0.446599。Schur 整体慢约 0.157 秒，峰值内存中位数减少约 6.8 MiB，Pd 上单独回退。保持负记录供派生和质疑。
- [自动检查](../tests)覆盖公开重算和浏览器操作。本机另用私有归档检查原始输出、运行轮次和输入的一致性。该自验没有增加独立复核数。
