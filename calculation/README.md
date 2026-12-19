# Open First Principles

比较第一性原理算法在相同实验和计算条件下的表现。第一个课题是 X 射线吸收谱（XAS）。

旧站已撤下。[新版设计稿](docs/site-design.md)供讨论。算法源码、任务、实验依据和历史结果仍在仓库内。下方命令生成本地评测文件。旧文档内的网页链接只作为历史记录。

[评测协议](docs/protocol.md) · [研究记录](research/records/) · [源码](engine/) · [贡献指南](CONTRIBUTING.md) · [独立复验](docs/adjudication.md)

## 本地复算

在 calculation 目录下使用 Python 3.10 或更高版本。

```sh
python3 -B tools/contributions.py check
python3 -B tools/build.py
python3 -B tools/report_ci.py
```

评测明细写入 `dist/calculation/evaluation.json`。按任务取得输入模板的流程见[源码与测量投稿](docs/contributions.md)。复算已有指标无需运行投稿代码。

## 贡献对象

|目录|用途|
|---|---|
|[catalog](catalog/) · [notes](notes/)|方法、体系、物理量、文献对照及研究记录|
|[benchmark](benchmark/) · [proposals](proposals/)|实验要求、组合关系和待复核的贡献提案|
|[tasks](tasks/)|期望的物理量、可用输入、实验条件及验收标准|
|[architectures](architectures/)|完整计算架构、数据依赖、反馈环与终止条件|
|[components](components/)|每个环节可替换的方法、实现语言、代码入口和检查|
|[submissions](submissions/)|组装后的实现、谱和配对计时记录|
|[engine](engine/)|FEFF10 原始、加速 LU 与 C++ Schur 求解的复算工具|
|[reference](reference/)|公开开发样本、独立条件对照与纳入榜单的版本记录|
|[tools](tools/)|评分、校验和复算工具|

## 复现 FEFF 计算

原实验在 Apple Silicon、macOS、GNU Fortran 15、clang++、Accelerate 上运行。需要本地 FEFF10 源包和匹配的串行可执行文件、make、NumPy 2。数值计算不会在公共 PR 的 CI 中重跑。请在独立的工作副本中使用自己的 FEFF 安装。

```sh
export FEFF_ZIP=/absolute/path/to/feff10.zip
export FEFF_SEQ=/absolute/path/to/feff10/bin/Seq
python3 -B engine/compile.py
python3 -B engine/test_schur.py
REPEATS=3 python3 -B engine/run.py
python3 -B tools/export.py runs/feff-YYYYMMDD-HHMMSS
```

最后一步在指定批次的 candidates 目录生成候选记录，便于检查和提 PR。它不会更新榜单。原实验中编译和计时脚本的哈希可在 [runner.json](reference/runner.json) 查看。两份算例的公开输入去除了内部标识并清理空白，标题行会影响输出文件的字节哈希。

[FEFF10 权利声明](engine/FEFF-LICENSE) · [实验数据授权](docs/data.md)

Based on or developed using Distribution: FEFF10.0 Copyright (c) 2020 FEFF Project, University of Washington and SLAC National Accelerator Laboratory. All rights reserved.
