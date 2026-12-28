# R18–R55 图灵机 Lean 源码集

[下载源码包](tm18-history.tar.xz) · [复核脚本](verify.py) · [校验值](SHA256SUMS) · [公开讨论 #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)

这里收录两条研究线。指定 R 起态表研究空带运行是否重复。[#9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 要求一张表同时满足全零启动、全部数对更新、单位输入输出和精确停机。**两项均未由本合集解决。** 不同表的部分结论不能拼成一张表的完整证明。

| 想查的结论 | 模块与入口 |
|---|---|
| 指定表及双向无限纸带语义 | `Base` 的 `action`、`Tape` 的 `full_equivalence` |
| 重复与六步信号的关系 | `FlowSignal54` 的 `once` 和 `six` |
| 单位输入精确停机与局部限制 | `UnitExit`、`Unbounded` |
| 行为题的机器和数对定义 | `FastCoreSkeleton` 的 `Spec` |
| 18 态同表启动和普通数对，缺单位输出 | `LaunchZero44` 的 `launch_and_rules` 和 `zero_no_boundary` |
| 超出状态预算的完整对照 | `Construct52` 的 `spec20` |

## 内容与许可

包内 `modules.tsv` 记录轮次、所属研究线、模块名、直接内部依赖和 SHA-256。`src/` 包含 1,488 个研究模块和 1,474 个必需的依赖模块，共 2,962 份源码，逐份匹配 R55 冻结摘要。部分原机轨道和时间界引用有限数值证书，保留了被直接或间接导入的证明。没有单独打包其他筛法项目或编译缓存。

`order.txt` 给出全量编译顺序。`9250.txt` 和 `R.txt` 分别包含两条研究线及各自需要的依赖，两者有重叠。`core.txt` 是省去若干大型数值证书及依赖它们的目标后的子集。

包内 `LICENSE` 和 `NOTICE` 保留 Apache 2.0 许可及来源。Sesame7 的 [17 态数对表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445)、[转向限制](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20779828)、[提前取余](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045) 均按其源文件明确标注的 Apache 2.0 许可收录。试除模块沿用 [Google DeepMind Cryptids](https://github.com/google-deepmind/cryptids) 等工作，详见源码文件头。研究及整理使用 OpenAI Codex 辅助。

## 复核

在本目录运行。默认只离线检查压缩包、内部文件哈希、模块索引、依赖闭包及编译次序。解包只允许常规文件和指定路径，新目录必须尚不存在。

```bash
set -euo pipefail
sha256sum -c SHA256SUMS
python3 -B verify.py
python3 -B verify.py --extract source
python3 -B verify.py --list --target FlowSignal54
```

编译需 Linux、Python 3.10 以上、elan、Lean 4.36.0 和 mathlib4 的 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。以下示例新建固定版本的 Lake 项目。获取依赖和缓存需联网。编译请在确认来源可信后进行。

```bash
set -euo pipefail
python3 -B verify.py --project replay
cd replay
lake exe cache get
lake env python3 -B ../verify.py --build --target Base UnitExit --replay
```

将 `Base UnitExit` 换为任意目标即可附带编译其依赖。也可将 `--target Base UnitExit` 换成 `--group 9250`、`--group R`、`--group core` 或 `--group all`。每次单线程在临时目录重建，完整检查耗时较长。`--replay` 追加逐模块内核重放。本次打包已复核所有文件与依赖，并用 `Base`、`UnitExit` 试跑编译和内核重放，未重新编译整套历史模块。
