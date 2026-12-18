# 如何参与 Open First Principles

[起草提案](https://xiaruizhan.github.io/physics/calculation/#join) · [题库](docs/tasks.md) · [分支图](https://xiaruizhan.github.io/physics/calculation/#history/M08/M05) · [科学验收](docs/reality.md) · [开发集协议](docs/protocol.md)

平台提供问题、计算图、可复算记录和验收程序。当前只开放 XAS。维护者与外部参与者遵循相同的开发集、独立复算和发布标准。

## 选择一种贡献

| 类型 | 最小贡献 | 验收依据 |
|---|---|---|
| 组件 component | 从已有版本选择节点，给出替换实现、输入输出和适用条件 | 固定其余节点，验证数值不变量、端到端表现和消融 |
| 方法 method | 给出方程、推导或数值算法、适用域和失败条件 | 可证伪预测、独立参照或独立实验 |
| 架构 architecture | 给出计算图、反馈状态与终止条件、完整可执行实现 | 复算闭环、实验准入和独立评审确认的实质突破 |
| 题目 benchmark | 定义样品、可观测量、独立实验或数学真值、允许输入及预算 | 确认数据授权、分组、容差、参考程序及失败案例 |
| 结果 result | 复现已登记版本，覆盖全部体系 | 完整输入、可追溯源码、环境和逐轮输出记录 |

## 从网页到拉取请求

1. 在[题目与方法](https://xiaruizhan.github.io/physics/calculation/#reviews/register)定义适用材料、观测量和验收协议，或选择一个已有任务。核对参考值、单位、形状和使用条款。要改变计算过程，可[编辑计算图](https://xiaruizhan.github.io/physics/calculation/#reviews/design/feff-fsr)或[登记源码](https://xiaruizhan.github.io/physics/calculation/#reviews/prepare/feff-fsr)。新增体系或物理量可随同一份 PR 一起申报。
2. [领取外部计算任务](https://xiaruizhan.github.io/physics/calculation/#reviews/measure)取得版本化输入、计分规则和提交模板。研究者与 Agent 使用相同的[任务清单](https://xiaruizhan.github.io/physics/calculation/workflows.json)。在自己的受信环境中计算，在网页预检结果。
3. 下载 ZIP 后按[投稿契约](docs/contributions.md)本地核对。将审核过的目录放进仓库副本的 calculation/contributions 下。在独立分支提交源码、使用条款、环境说明、评测输入和可公开的派生物。在 GitHub 向 xiaruizhan/physics 的 main 开 PR，保留链接。网页不托管凭据，下载和预检不产生 PR。
4. 在 [PR 列表](https://xiaruizhan.github.io/physics/calculation/#reviews/pulls)追踪状态，在同一分支补交缺失内容。CI 列出适用题目并复算支持的轻量指标。修订已发布版本时请另取标识，声明带摘要的父版。评审者可记录异议，参阅[复核与准入条件](docs/adjudication.md)。
5. 合入后，在[贡献索引](https://xiaruizhan.github.io/physics/calculation/contributions.json)核对版本、匹配和结果，在[发布记录](https://xiaruizhan.github.io/physics/calculation/publication.json)查验 Git 历史，在[独立复验状态](https://xiaruizhan.github.io/physics/calculation/checks.json)查看尚缺的证据。代码登记、成绩复算与科学准入是不同决定。

## 旧版固定开发集的提案通道

以下目录仅适用于既有 FEFF10 开发基准，通用架构、任务与源码请走上方流程。

1. 点选现有版本，选择「从此版本分支」或从计算图进入具体节点。新架构、方法和评测可从独立提案开始。标记算法、材料体系和物理量。已登记题目锁定物理量和可选体系，算法可以超出题目列出的候选路线。
2. 填写一个唯一编号、研究假设及可执行的验收办法。组合时列出两个已评测的父版本。网站保存在本机的草稿可随时清空。GitHub 预览会把表单字段放进链接，只对允许公开的说明使用此功能。全新题目可从 [题目讨论](https://github.com/xiaruizhan/physics/issues/new?template=task.yml) 开始。
3. 导出的 JSON 以提案编号命名，提交到 [proposals](proposals/)。新题先按 [示例](tasks/tio.json) 注册，保持 design 状态。引入独立的版本 ID，保留旧版本。CI 会核验父记录摘要、三维标签、题目和阶段。一个合并的提案仍然只是提案。
4. 在独立代码分支上提交实现、运行脚本、必要测试和适用范围。完整架构按 [A02](architectures/A02.json) 声明节点、端口和反馈。更改已冻结的架构或组件时另建版本。声明原始来源、重分发条款和贡献者角色。若有智能体参与，记录模型、尝试次数、研发算力与人工修改。避免上传未授权的原始样品、第三方求解器和隐藏集。
5. [复算并导出](README.md) 的实际候选记录放入 submissions/，和提案使用独立编号。CI 校验声明、覆盖率、谱与计时，重算冻结开发榜并执行浏览器测试。评审在独立环境复核代码、输入和物理意义。公共 CI 不负责执行投稿的 FEFF 作业。实验资格、时间与主版合入均需独立证据。

## 设计架构和撰写研究记录

[架构编辑器](https://xiaruizhan.github.io/physics/calculation/#design/A02) 支持从模板分支、增删节点、选择输入、声明组件与迭代停止条件。检查结构后，下载文件到对应目录。架构的声明要与提案、可执行源码、复算脚本一起评审。浏览器校验只覆盖结构与声明的完整性。

在[研究记录](https://xiaruizhan.github.io/physics/calculation/#community/write)选择两个不同的开发方案和一个材料，写明假设、证据、局限，可插入实测对照。导出后将 JSON 提交到 [notes](notes/)。网页自动保存草稿，不会自动公开。记录的作者、审阅和修订在 GitHub 拉取请求与文件历史中追踪。公开讨论和修订需由贡献者自行确认。勿附未获授权的原始数据。

[目录说明](docs/catalog.md)给出候选标签与证据等级。新增方法应同时提交官方文档、适用体系与物理量、必要输入和失败边界。

## 实际复核

在 calculation 目录中运行下列命令。浏览器测试需要本机 Chrome。

```sh
python3 -B tools/build.py
python3 -B -m unittest discover -s tests -v
c++ -std=c++17 -Wall -Wextra -Werror -fsyntax-only engine/embedding.cpp
npm ci --ignore-scripts --no-audit
for suite in tests/*.cjs; do node "$suite" || exit 1; done
```

冻结的预测记录和协议由 [reviewed.json](reference/reviewed.json) 校验。新提案和未复核的运行不会进入前沿。评审如发现评分问题，应保留已有版本、说明变更原因，冻结新题目版本，并在同一规则下重新计算所有适用方法。不能把两版成绩混排。

[实验引用](docs/data.md) · [FEFF10 权利声明](engine/FEFF-LICENSE)
研究计划、记录和独立验收的贡献方式见[研究手册](docs/research.md)。在贡献中明确算法、材料体系、物理量、作者、自动化工具、原始假设、运行环境、失败记录、父凭证和能否重放。请先运行公开校验，保留本地私有输入和完整日志。
