# UnarySampleKit 投稿材料

[打开社区工具候选表单](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/issues/new?template=community-tool.yml&title=%5B%E7%A4%BE%E5%8C%BA%E5%B7%A5%E5%85%B7%E5%80%99%E9%80%89%5D%20UnarySampleKit&author=STARDUSTLC666&source_commit=https%3A%2F%2Fgithub.com%2FSTARDUSTLC666%2Fgoldbach18-research-notes%2Fblob%2F8ccdc9a68d32299b977698ecd95eec9991fedafa%2Ftools%2FUnarySampleKit%2Flean%2FGoldbachCircleToolkit%2FUnarySampleKit.lean&proposal_link=https%3A%2F%2Fgithub.com%2FCGandGameEngineLearner%2Fgoldbach-proofs%2Fdiscussions%2F9250&proposal_status=3&reusable_content=GoldbachCircleToolkit.UnarySample.realizable_iff%20gives%20an%20exact%20k-period%20test%20for%20unary%20sample%20consistency.%20small_obstruction%20extracts%20at%20most%20k%20samples%20of%20each%20sign%20when%20infeasible.%20Source%2C%20examples%2C%20audit%20and%20four-file%20patch%20in%20https%3A%2F%2Fgithub.com%2FSTARDUSTLC666%2Fgoldbach18-research-notes%2Fblob%2F8ccdc9a68d32299b977698ecd95eec9991fedafa%2Ftools%2FUnarySampleKit%2FREADME.md&direct_imports=Mathlib%20only%2C%200%20community%20dependencies&closest_module=FiniteCoveringPigeonholeKit%20bounds%20cover%20size.%20This%20kit%20gives%20both%20directions%20for%20deterministic%20unary%20samples%2C%20with%20a%20realizing%20orbit.&verification=0&verification_details=Lean%204.36.0%2C%20Mathlib%20fc4f59e577feb1a4956671bc04ac18aaaf8cd842.%20Strict%20compilation%2C%20verify_full_mathlib.py%20with%20standard%20axioms%2C%20leanchecker%20and%20four%20offline%20checks%20exit%200.%201007%20tests%2C%205%20skipped.%20Run%20lake%20env%20bash%20check.sh.%20https%3A%2F%2Fgithub.com%2FSTARDUSTLC666%2Fgoldbach18-research-notes%2Fblob%2F8ccdc9a68d32299b977698ecd95eec9991fedafa%2Ftools%2FUnarySampleKit%2Faudit.txt&reuse_cost=At%20most%20k%20*%20%7CY%7C%20*%20%7CN%7C%20triples.%20Requires%20a%20deterministic%20unary%20orbit.&attribution=STARDUSTLC666%2C%20Apache-2.0.%20GPT-6%20%2F%20Codex.%20Automated%20verification%2C%20no%20human%20review%20yet.) · [官方模板](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/blob/main/.github/ISSUE_TEMPLATE/community-tool.yml) · [返回模块说明](README.md)

以下是可核对的投稿内容，链接指向固定版本。此文件不代表工具库已收件或合入。

### 作者 / 提交者

STARDUSTLC666

### 固定 commit 的源码链接

[UnarySampleKit.lean](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/lean/GoldbachCircleToolkit/UnarySampleKit.lean) · [三个示例](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/lean/Examples/UnarySampleKitDemo.lean) · [四文件补丁](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/UnarySampleKit.patch) · [独立复验](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/README.md)

### PR / 讨论链接

应用动机来自 [18 态图灵机讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)。这个模块只依赖有限轨道的数学结构，可独立复用。

### 相关 PR / 讨论状态

已在其他仓库验证。当前 GitHub 连接无法创建 fork，随附可直接应用于本库 [6bad398](https://github.com/goldbach-proofs-resources/goldbach-grh-circle-toolkit/commit/6bad3984185e7975ac0c78807ee122c175cdc78a) 的补丁，申请候选审核。

### 可复用的声明或思想

在 `GoldbachCircleToolkit.UnarySample` 下，给定自然数 k 和两组有限时刻 Y、N，问是否存在 `Fin k` 上的起点、自映射与布尔标签，使轨道在 Y 上为真、N 上为假。时刻从 0 开始，允许闲置状态。

* `realizable_iff` 给出充要条件。枚举周期 p 从 1 到 k。若正反样本有相同下标，或二者均不小于 k−p 且模 p 相等，则排除此周期。至少有一个周期存活恰好等价于可实现。逆向给出具体转移 `advance` 和标签 `output`。
* `small_obstruction` 证明不可实现时总有至多 k 个正例和 k 个反例构成的不可实现子样本。
* 示例中，要求第 59 步为真、第 119 步为假，六态不行，七态可行。再要求第 0 步为真，七态也不行。

### 直接 imports

`import Mathlib`。一个直接依赖，社区模块依赖闭包为空。示例单独导入本模块。

### 与本仓最接近模块的差异

`FiniteCoveringPigeonholeKit` 处理有限覆盖的容量界。这里需要沿时间迭代同一映射，从首次状态碰撞得到必要条件，再证明最长前缀的循环图足以实现所有通过测试的样本。

### 验证证据

仅作者报告。尚待他人独立复验。

### 验证细节 / 复现命令

Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。应用补丁后的本地结果如下，各命令退出码均为 0。

```text
python3 .github/scripts/main_guard.py       PASS (3840 files)
python3 scripts/check_tool_catalog.py       PASS (schema_version 1)
python3 scripts/check_links.py              5729 links, broken 0
python3 -m unittest discover -s tests       Ran 1007 tests, OK (skipped=5)
```

使用 `scripts/verify_full_mathlib.py` 逐项审核本体及示例中 14 项显式命名的定义和定理，仅允许 `propext,Classical.choice,Quot.sound`。两个新增模块均已严格编译并通过 `leanchecker --verbose`。[完整公理输出与重放记录](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/audit.txt)。在上面独立目录运行 `lake exe cache get` 后执行 `lake env bash check.sh` 即可复核。未运行全库 Lean 编译。

### 复用成本与约束

`periods` 至多检查 k·|Y|·|N| 个三元组。只适用于确定性一元轨道。将结论用于能改写工作区的机器时，需要另证归约。小证书界未声称最优。

### 拟保留的归属

STARDUSTLC666，Apache-2.0。用经典有限轨道论证推广本人研究笔记中的七控制位测试。[来源记录](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/8ccdc9a68d32299b977698ecd95eec9991fedafa/tools/UnarySampleKit/docs/attribution.d/UnarySampleKit.md)。

生成模型为 GPT-6，Harness 为 Codex，版本号未知。核验由程序和代理完成，未经人工逐行审阅。

### 提交前确认

- [x] 所列链接可公开复查，不含私密证明、凭据或第三方源码。
