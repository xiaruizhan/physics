# 独立复核与科学准入

当前两项 XAS 结果使用公开开发样。平台可以复算误差和资源记录，**这批数据永久不能取得科学或应用准入**。后续须用新的独立任务重新提交。

[投稿与签署规则](contributions.md)用于登记代码、版本、结果和复核意见。[离线裁决工具](../tools/adjudication.py)仅输出建议。它不会上传证据、运行投稿代码、修改排名或授予任何权限。Pages 和 PR 构建只读取公开缺项，不读取维护者的记录。

## 公开状态

在 calculation 目录执行 `python3 -B tools/adjudication.py public`。输出按结果标识索引。网页使用同一个纯函数 `public_checks(data)`。

| 阶段 | 接下来要做的事 |
|---|---|
| development | 提交新任务的独立测量，保留开发结果供诊断 |
| replay | 补全可复算数值和受信评分器。纯人工证据暂不晋级 |
| objection | 处理反对或证据不足意见，保留原案。修改后用新版本送审 |
| identity | 独立核实签署人、角色和固定提交 |
| review | 补足代码、物理、数学、实验、性能和独立复算六类复核 |
| evidence | 由独立维护者离线核对预登记、实验、贡献和预算 |

阶段表示首个阻断项。完整原因见 `blockers` 和 `reasons`。同一角色多份支持只算一次。任何反对或证据不足的意见均会阻断，不通过多数表决覆盖。公开网页始终不据此颁发资格。

## 维护者离线操作

使用受信工具的固定检出版本。把复核记录放在**整个仓库之外**的独立受控目录。下列命令中的 `REVIEW_DIR`、`RESULT_ID` 和 `REVIEWER` 由维护者在自己的环境中指定。保留每次记录的独立副本。

```sh
python3 -B tools/adjudication.py draft "$RESULT_ID" --maintainer "$REVIEWER" > "$REVIEW_DIR/draft.json"
python3 -B tools/adjudication.py check "$REVIEW_DIR/record.json" --maintainer "$REVIEWER"
```

1. 根据草稿另存 `record.json`。草稿绑定任务及结果的标识与规范化 SHA-256，所有身份默认未确认，四项证据均为空。不要从 PR 接收现成信任清单。
2. 维护者通过机构身份、签名核验及利益关系调查，独立确认签署人与对应固定 GitHub 提交。核对每条意见的 review、reviewer、role、commit、subject、evidence 后，才可将该条 verified 置为 true。签署提交、评审摘要、结果摘要或独立证据字节有误，工具即拒绝。独立证据须为非空 JSON 对象。
3. 维护者不得为该结果、任务、对应方法、架构、实现、组件、相关体系与物理量、祖先或对照的参与者，也不能同时复核本案。核实的复核人亦需回避利益关系。工具按已登记账号检查，别名、机构关联、专家能力和签名真实性由维护者另行核实。命令行用户名和提交网址本身无法证明身份。
4. 核对下节四份独立记录。写入与清单同目录的普通文件，把文件名和原始字节 SHA-256 填到对应字段，例如 `{"path":"policy.json","sha256":"待替换为64位小写十六进制摘要"}`。文件摘要可用 `shasum -a 256 policy.json` 核对。记录缺失时保留 null。实验及预算报告须绑定原始预登记版本。
5. 执行 check。退出码 0 表示成功生成建议，仍需核对 `scientific`、`application` 和各自的 `blockers`、`applicationBlockers`。输入不合法返回 2。保留输出的 `recordSHA256` 及原始记录。输出不写回仓库，不自动合并。

## 四份附件

附件外层使用 JSON 对象，包含 `kind`、`subject` 和 `data`。kind 是下列四个名称之一。policy 的 subject 原样复制草稿的 task，另三份复制草稿的 subject。experiment 和 budget 还需在外层添加 `policySHA256`，值为 policy 文件的原始字节摘要。以下列出 data 的字段。

| 附件 | 由独立维护者提供的内容 |
|---|---|
| policy | release 为 independent，protocol 与任务一致，registeredBeforeRun 经核验为真，quantile 为 0.95。required 列出所有指标，limits 为每个体系、每项指标的固定上限。resources 按规模给出 memoryMiB 和 failureRate 上限。保留预登记时间与原始档案，软件无法自行判断登记是否早于运行 |
| experiment | cohort 为独立实验批次摘要，禁止直接复用公开参考摘要。independentTruth 逐项记录实验条件，bounds 按体系、指标给出独立计算的非负误差上界，覆盖所有体系和指标 |
| contribution | rationale 记录专家判断依据。closedLoop、reproducible、testsComplete、ablation 逐项确认。newArchitecture、newPhysics、meaningfulAccuracyGain 至少一项有实质突破。所有判断均用布尔值 |
| budget | baseline 原样复制结果所绑定的基线引用。paired 核实同机、同流程的配对复测。noCriticalRegression 由维护者核对。scales 必须覆盖预登记的每种规模，各含 seconds、baselineSeconds、memoryMiB、failureRate。失败率按 0 到 1 的比例填写 |

**实验门槛。** 按独立样品和设施分组估计配对误差的 95% 上界，判断每项上界是否不超过预登记上限。工具核对外部上界与阈值，不从公开开发样估计独立置信区间。通用 values/1 至少评估 mae，使用任务声明的量纲。independentTruth 须确认结构、同批重复、留出样品与设施、独立复算和中间数值检查，字段依次为 `structureConfirmed`、`sameBatchReplicates`、`heldOutSpecimensAndFacilities`、`independentReproduction`、`intermediateNumericsCleared`。

XAS 任务沿用 [science.gate](../tools/science.py)，另需参考箔与分辨率、预边及吸收边覆盖。指标和字段见[开发协议](../benchmark/experiment.json)。该文件仅供查看名称，不能改成独立实验记录。实际提交还受[冻结任务](../contributions/xas-window/manifest.json)限制。

**两级建议。** 完整复核、独立实验、预算证据与实质贡献缺一不可。通过科学条件后，应用层还要求所有规模均不变慢、至少一种严格加速、内存与失败率达标、无关键退步。公开同条件对照已有整链耗时退步时，保留该阻断。计时与资源报告须由维护者复核真实性。程序无法仅凭摘要证明测量真实。

[隔离测试](../tests/test_adjudication.py)包含临时标量任务的通过例、身份冲突、变更阈值、空证据、异议和开发样永久阻断。运行 `python3 -B tests/test_adjudication.py -v`。所有通过例均为测试数据，不形成任何有效认可。
