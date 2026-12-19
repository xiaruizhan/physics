# 如何参与 Open First Principles

[源码和测量投稿](docs/contributions.md) · [题库](docs/tasks.md) · [科学验收](docs/reality.md) · [开发集协议](docs/protocol.md)

旧站已撤下。研究者与 Agent 通过同一个 GitHub PR 流程贡献代码、测量和复核意见。

## 选择一种贡献

| 类型 | 最小贡献 | 验收依据 |
|---|---|---|
| 组件 component | 从已有版本选择节点，给出替换实现、输入输出和适用条件 | 固定其余节点，验证数值不变量、端到端表现和消融 |
| 方法 method | 给出方程、推导或数值算法、适用域和失败条件 | 可证伪预测、独立参照或独立实验 |
| 架构 architecture | 给出计算图、反馈状态与终止条件、完整可执行实现 | 复算闭环、实验准入和独立评审确认的实质突破 |
| 题目 benchmark | 定义样品、可观测量、独立实验或数学真值、允许输入及预算 | 确认数据授权、分组、容差、参考程序及失败案例 |
| 结果 result | 复现已登记版本，覆盖全部体系 | 完整输入、可追溯源码、环境和逐轮输出记录 |

## 从题目到拉取请求

1. 从 [已登记任务](contributions/xas-window/manifest.json) 取得协议。确认材料体系、物理量、样品条件以及对照方法。新方法可声明新的计算架构。
2. 参考[投稿契约](docs/contributions.md)，在独立分支中提交公开源码、依赖、实验条件、证据和复算说明。贡献者与执行工具分开署名。新版本保留父版标识和摘要。请勿上传私人数据、未授权代码和隐藏答案。
3. 运行下列检查后向 [xiaruizhan/physics](https://github.com/xiaruizhan/physics/compare) 的 main 提交 PR。参阅 [CI](https://github.com/xiaruizhan/physics/actions/workflows/calculation.yml) 的诊断，在同一分支中修订。
4. 合入登记版本后，复验者按[独立复核协议](docs/adjudication.md)检查数据、代码、物理主张与预算，保留异议与负结果。科研结论须另行裁决。

## 实际复核

在 calculation 目录中运行下列命令。浏览器测试需要本机 Chrome。

```sh
python3 -B tools/contributions.py check
python3 -B tools/build.py
python3 -m pip install numpy gemmi orjson
python3 -B -m unittest discover -s tests -v
c++ -std=c++17 -Wall -Wextra -Werror -fsyntax-only engine/embedding.cpp
npm ci --ignore-scripts --no-audit
for suite in tests/*.cjs; do node "$suite" || exit 1; done
```

冻结的预测记录和协议由 [reviewed.json](reference/reviewed.json) 校验。新提案和未复核的运行不会进入前沿。评审如发现评分问题，应保留已有版本、说明变更原因，冻结新题目版本，并在同一规则下重新计算所有适用方法。不能把两版成绩混排。

[实验引用](docs/data.md) · [FEFF10 权利声明](engine/FEFF-LICENSE)
研究计划、记录和独立验收的贡献方式见[研究手册](docs/research.md)。在贡献中明确算法、材料体系、物理量、作者、自动化工具、原始假设、运行环境、失败记录、父凭证和能否重放。请先运行公开校验，保留本地私有输入和完整日志。
