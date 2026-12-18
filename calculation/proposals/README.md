# XAS 提案

[从已有版本起草](https://xiaruizhan.github.io/physics/calculation/#join/component/M05/response) · [验收与投稿](../CONTRIBUTING.md)

将网页导出的提案保存到此处，每个文件使用提案编号加 .json。CI 读取所有 JSON 并核对父版本的完整记录摘要和三个标签。下例仅演示格式，未提交或计分。

```json
{
  "id": "block-solver-example",
  "status": "proposal",
  "task": "xas-k",
  "protocol": "XAS-K/0.2.0",
  "type": "component",
  "tags": {"algorithm": "block-solver-v1", "systems": ["FeO", "Pd"], "observable": "吸收谱 μ(E)"},
  "parents": [{"id": "M05", "sha256": "3c01a8692763d450cf51efad930604464d5cc9197da46a90bc249850476f2cd1"}],
  "target": "response",
  "contribution": "solver",
  "hypothesis": "对吸收块单独求解可以降低整链时间。",
  "test": "固定物理模型，核验多尺度残差、谱差上界及相同硬件下的整链重复时间。"
}
```
