# Open First Principles · XAS

[评测网站](https://xiaruizhan.github.io/physics/calculation/) · [架构榜](https://xiaruizhan.github.io/physics/calculation/#front/M05/all/arch) · [问题设计](docs/tasks.md) · [验收协议](docs/protocol.md) · [实验准入](docs/reality.md) · [演化与合并](https://xiaruizhan.github.io/physics/calculation/#history) · [数据出处](docs/data.md) · [参与贡献](CONTRIBUTING.md)

Compare full XAS calculation pipelines on the same measured spectra and hardware. The public development set covers six transmission scans, two nominal materials, two graph topologies, eight implementations and three interleaved timing rounds. The build recomputes the accuracy–runtime frontier from machine-readable submissions. All existing scores are exploratory and visible to participants.

## 开始使用

[工具基线](https://xiaruizhan.github.io/physics/calculation/#baselines) · [研究项目](https://xiaruizhan.github.io/physics/calculation/#research) · [研究者榜](https://xiaruizhan.github.io/physics/calculation/#researchers) · [项目设计](docs/design.md) · [首次运行与研究结果](docs/research.md) · [复审](docs/review.md)

[查找计算方法](https://xiaruizhan.github.io/physics/calculation/#methods) · [任务地图](https://xiaruizhan.github.io/physics/calculation/#tasks) · [计算图](https://xiaruizhan.github.io/physics/calculation/#architectures) · [实验工作台](https://xiaruizhan.github.io/physics/calculation/#lab) · [研究社区](https://xiaruizhan.github.io/physics/calculation/#community)

查找材料与物理量时，可从[方法目录和文献证据](docs/catalog.md)进入。使用个人数据时，[工作台指南](docs/workbench.md)说明浏览器导入、实验报告、本机 FEFF 与多位点合成。机器可读的[开发评测数据](https://xiaruizhan.github.io/physics/calculation/evaluation.json)与网页由同一次构建生成。

## 本地运行

在仓库的 calculation 目录中执行以下命令。站点生成只依赖 Python 3.10+ 标准库。

```sh
python3 -B tools/build.py
python3 -m pip install numpy gemmi orjson
python3 -B -m unittest discover -s tests -v
python3 -m http.server 8080 --bind 127.0.0.1 --directory dist
```

打开 [本机网站](http://127.0.0.1:8080/calculation/)。站点也能从 dist/calculation/index.html 离线读取。界面测试使用 Node.js、Chrome 和固定版本的 playwright-core。

```sh
npm ci --ignore-scripts
node tests/browser.cjs
node tests/studies.cjs
```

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
|[site](site/) · [tools](tools/)|原生网页与评分、构建程序|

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
