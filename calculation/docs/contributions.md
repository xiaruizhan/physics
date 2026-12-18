# 提交源码、计算架构与外部测量

GitHub 仓库保存公开源码、版本契约与证据。Pages 展示结果。标准库[校验器](../tools/contributions.py)编译贡献目录，检查依赖并重新计分。研究者在自己的计算环境运行程序。校验器不会导入贡献的代码，不执行构建命令、模型或网络下载。请使用维护者信任的校验器和固定参考数据复核外部投稿。评审者须另行审查来源与授权。

## 第一次贡献

在仓库的 calculation 目录执行。把命令中的用户名、文件和许可证换成本人的真实信息。以下流程适用于替换实空间多重散射求解器。

```sh
python3 -B tools/contributions.py init my-solver --author YOUR_NAME \
  --source path/to/solver.rs --language Rust --license MIT \
  --title 我的求解器 --summary 保持物理不变替换求解器
python3 -B tools/contributions.py check my-solver
python3 -B tools/contributions.py pack my-solver --out my-solver.zip
python3 -B tools/contributions.py verify my-solver.zip
```

工具生成 `contributions/my-solver/manifest.json` 和 `src/solver.rs`。打开清单，核对模板里的输入、输出、物理假设、材料和精度检验是否适用。提交此目录的 PR。压缩包用于离线移交和核验，保留仓库相对路径。引用已登记源码的包只存引用，需在同版本仓库中核对。没有测量时只收录源码，不产生预测成绩。

新组件默认以[现有 C++ 接口](../contributions/schur-projector/manifest.json)为模板。若提交可独立计算整条谱的实现，可选择[计算架构](../contributions/feff-fsr/manifest.json)或已有实现作为起点。

```sh
python3 -B tools/contributions.py init my-engine --template feff-fsr \
  --author YOUR_NAME --language Julia --source path/to/main.jl --license MIT \
  --build 在独立环境按源码说明运行 --title 自有实现 --summary 终态芯空穴与散射谱
python3 -B tools/contributions.py match my-engine
python3 -B tools/contributions.py match xas-window
python3 -B tools/contributions.py template --task xas-window --implementation my-engine > predictions.json
```

如采用完全不同的物理架构，先按下表提交自己的 architecture，再以它作为模板。已有实现派生时，CLI 保留父版本引用并重置组件绑定，逐个核实真正使用的节点。清单、读我文件和引用不应包含未授权源码、原始实验、私人路径或凭据。

## 多语言源码一次登记

每个源文件使用一组 `--source 文件 --language 语言`，第一个文件是公开入口。以下示例同时登记 C99 驱动和 Fortran 求解器，生成两个源文件及其摘要。若全部文件使用相同语言，只需提供一次 `--language`。

```sh
python3 -B tools/contributions.py init mixed-kernel --author YOUR_NAME \
  --source driver.c --language C99 \
  --source diagonal.f90 --language 'Fortran 2008' \
  --title 多语言响应求解器 --summary 保持输入输出约定 --license MIT
python3 -B tools/contributions.py check mixed-kernel
```

默认仅复制选中的文件，按文件名平铺到本条目的 src 目录。可在 init 中增加 `--source-root project`，并明确写出 `--source project/core/solver.c`、`--source project/wrapper/solver.c`，保留两层目录。源文件和语言按给出顺序配对。拒绝重名、越过指定目录、非 UTF-8 文件及无法配对的语言。新条目通过整体验证后才写入目标位置。单一语言命令保持可用。

## 批量核验同一 PR

第一次引入体系和物理量时，两个方向可能互相引用。可直接把同一组新目录交给 check，也可以整体打包给复核者。以下使用[隔离复查](contract-review.md)里的示例名，在实际 PR 中替换为对应的条目标识或目录。

```sh
python3 -B tools/contributions.py check degenerate detuned roots
python3 -B tools/contributions.py pack degenerate detuned roots --out one-pr.zip
python3 -B tools/contributions.py verify one-pr.zip
```

手中已有多个 ZIP 时，运行 `python3 -B tools/contributions.py verify degenerate.zip detuned.zip roots.zip`。目录和 ZIP 可以混用。新任务、架构、实现、源码、两版测量也能放在同一包中。校验先在内存中汇总全部条目，再解析引用、检查端口、重算成绩。参数顺序不影响结果。任何一项缺失、重复、试图覆盖已有版本、文件大小写冲突或摘要不符，整批失败。不会解压或写入接收仓库。成功后由维护者检查同一 PR 的完整变更。独立 ZIP 未携带的既有依赖仍需存在于复核者的检出版本。

## 在本机运行后提交数据

机器可读的[示例回传格式](../contributions/xas-predictions.template.json)绑定仓库已有 Schur 实现。使用上面的 template 命令可为新实现生成对应引用。空数组和 null 是待填项，直接投稿会失败。

- 保留 task、implementation 和 inputs 的摘要。它们分别锁定任务、实现和结构。计算前核对[公开输入](../engine/inputs)及[实验许可](data.md)。
- environment 包含操作系统、硬件型号、线程数和实际批次名。每轮保留所有体系的 values、seconds、memoryMiB。速度是从输入准备完毕至物理计算和结果文件写完的墙钟时间。内存为该次计算的进程峰值驻留集，MiB。自行报告的计时未获平台独立确认。
- 按[开发协议](protocol.md)，FeO、Pd 分别以 7112 和 24350 eV 为标称 K 边，边后 10 到 40 eV 每 0.25 eV 取一点。values 是 121 个有限、非负、梯形积分均值为 1 的预测值。不得使用目标扫描调能移、展宽或筛选窗口。每个体系三轮，全部保留。各材料对其扫描等权计算 MAE，再对独立轮次和各材料取均值。时间按每轮各材料合计的中位数，内存按每轮最大值的中位数。
- 手工检查后，在仓库中生成独立结果条目。可用 `--baseline` 绑定同一任务的旧结果。跨机器、批次或线程时只能对照误差。缺失计时、漏样、维度不匹配和非有限数值将被拒绝。

```sh
python3 -B tools/contributions.py result my-engine-first --author YOUR_NAME \
  --evidence predictions.json --title 第一次评测 --summary 记录全部三轮 --license CC-BY-4.0
python3 -B tools/contributions.py check
python3 -B tools/contributions.py pack my-engine-first --out my-engine-first.zip
```

将实现、其新依赖以及结果的目录一起提交 PR。当前精度评分来自开发样。旧榜、物理合并与应用资格维持原有准入要求。新的提交不会直接覆盖正式排名。

## 清单和扩展约定

每个条目是 `contributions/<id>/manifest.json`，schema 为 `ofp-contribution/1`。标识使用小写字母、数字与连字符，最长 63 个字符。文件为 UTF-8。一次批量核验或交接包最多 128 个文件，单文件最多 2 MB，总计 12 MB。请为每次升级分配新 id，增加整数 version，并在 parents 填前代 id 和 sha256。清单摘要对按键排序、紧凑编码、保留 Unicode 的 JSON 取 SHA-256。文件摘要直接对字节计算。已有对象及其反向依赖不能无痕更新。可从 `python3 -B tools/contributions.py list` 查询每个条目的摘要。

|类型|详细内容和约束|
|---|---|
|system|name 与 structure 指向一个公开、可重复的输入文件。结构或样品版本变化时使用不同名称|
|observable|name、definition 明确单位、提取法和适用窗口|
|method|equation、prediction 和 failure 说明理论、预言与反例|
|architecture|method 可指向理论或为空。graph 可任意拓扑，按端口的物理量、单位和形状检查依赖。iteration 声明局部状态、停止条件和迭代上限。拒绝未连接节点与循环依赖|
|component|stage 为架构中的节点标识，entry 为已提交源码，test 给出可核对条件|
|implementation|architecture 指向架构。bindings 将被替换节点关联到具体组件。entry 与 build 说明源码入口和构建方法|
|task|protocol 固定条件，reference 固定参考，repeats 固定轮次，evaluator 选择可信评分器|
|result|task、implementation、evidence、selector、baseline 建立结果与证据关系。外部整批投稿的 selector 为空|
|review|result 绑定特定结果，role 说明职责，verdict 给出意见，rationale 说明理由，evidence 关联独立材料，attestation 可指向固定的 GitHub 提交|

所有条目均给出完整 tags、contract、author、agent、roles、license、summary、title、source、parents 和 details。方法标签在开放任务可以是星号，具体贡献需锁定方法。匹配器同时检查材料覆盖、观测、开放或限定算法、输入可得、输出完备与条件一致。贡献语言由源文件声明。每个已注册组件可以被多个架构引用。未公开的依赖要说明取得条件，不能把仅有接口的源码称作可独立复算的整套程序。

目前提供三种内置评分方式。新增评分器需要独立审查和新版本。

|评分器|输入与限制|
|---|---|
|xas-k/1|冻结的 K 边任务。对既有批次重新插值并复算。外部实现使用等长预测数组|
|values/1|通用标量或向量。参考 JSON 的 inputs 是各体系输入摘要，targets 的键为体系名、值为一个或多个参考向量的数组。标量使用长度一的向量。MAE 仅衡量数值差异，适用范围由任务条件指定|
|manual/1|只登记有版本引用的证据。无可信评分器时保持分数为空|

公开贡献的 roles 是自报分工。review 的署名、提交 URL 和校验和均不能独立证明身份。只有由仓库之外的维护者提供、逐条匹配角色、签署人、证据和结论摘要的确认才能计为核实角色。默认 Pages 构建没有此类授权。作者、实现、架构、组件和题目的利益相关者不能自审。身份确认也不会替代盲测、独立实验和同行判断。当前协议不颁发科学或应用准入。

## 已有真实示例

[加速 LU](../contributions/blas-check/manifest.json)和[Schur 分块](../contributions/schur-check/manifest.json)用同一批次、同一终态芯空穴模型，复核[公开运行记录](../branching/records/branch-513c06266070bd148d6f.json)。校验器从原生理论谱两列自行插值、积分，并核对每材料和整批结果。两组 MAE 均约 0.446599，差值 1.77×10⁻⁸，小于数值容差。Schur 的三轮端到端时间分别增加约 0.065、0.157、0.399 秒。汇总内存中位数下降约 6.8 MiB，但 Pd 的内存单独上升。以上是一次既有开发批次的计分回放，无法确认稳定加速。比较会保留正、负及无变化的指标。不能用旧结果冒充新实现，不能把源码验收当成独立复算。

## 从任务派生和绑定节点

从任务派生架构时在 `details.task` 中保留原题的 id 和 sha256。验证器会检查其体系、物理量和实验条件。架构本身仍可独立登记。来自已有架构的子版还要保留 parents 引用，避免同名更换接口。网页设计器和本地校验使用相同的契约。

```sh
python3 -B tools/contributions.py init my-projection --template feff-fsr \
  --author YOUR_NAME --source path/to/driver.cpp --language C++ --license MIT \
  --bind response=schur-projector --build 见源码构建说明 \
  --title 响应求解器实现 --summary 按接口调用已登记的分块求解器
python3 -B tools/contributions.py check my-projection
```

每个替换节点写一次 `--bind`。绑定引用组件版本摘要，检查节点、端口、条件和材料范围。仍需评审实现是否实际调用了对应源码，再审查逐材料回归和独立计时。
