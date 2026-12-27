# 图灵机研究 · R41–R42

**尚未解决 #9250，也未判定指定 R 起态机是否从空带永不重复。** 这里发布阶段性证明和可复验的局部排除，不申请验收或积分。

| 方向 | 已验证的结果 | 新增模块 |
|---|---|---:|
| [#9250 共用回写](shift/README.md) | 给出逐层加假设的状态下界。C0 停机且两处读零左移到指定角色的子类最少 21 态，附 28 步启动的完整见证 | 34 |
| [指定的另一张 18 态表](motion/README.md) | 四次状态读数刻画首次入环，量化局部检查成本，排除两类归纳不变量 | 43 |
| [十五态固定核](sparse/README.md) | 排除不用 Y0 的最后十组接线。仅允许 X0 作为核外实际读零动作的分支至少 16 态 | 14 |

本轮新增 91 个模块均已在 Lean 4.36.0 严格单线程编译并逐模块用 `leanchecker --verbose` 重放。231 项公理查询均只见标准公理或其子集。各组 `audit.txt` 为新增模块的编译输出和重放记录。历史依赖使用已有的编译结果。`shift` 直接提供完整源码。`motion` 和 `sparse` 将历史依赖的 Lean 源码放在各自的 `dependencies.tar.xz` 中。压缩包只含平铺的 Lean 文件。`order.txt` 给出完整次序，`new.txt` 列出此次新增模块。

## 复验方法

需要 Bash、Python 3、tar、xz 及 Lean 4.36.0。Mathlib 固定到 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录使用 elan 和随附的 Lake 配置。准备好同版本 Mathlib 及绝对路径 `LEAN_PATH` 时可跳过缓存准备。

```bash
set -euo pipefail
sha256sum -c SHA256SUMS --quiet
python3 -B shift/sample41.py | cmp - shift/sample41.csv
lake exe cache get
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(dirname "$(lake env which lean)"):$PATH"
bash check.sh shift
```

另两组分别运行 `bash check.sh motion` 和 `bash check.sh sparse`。它们的历史依赖较多，编译需要更长时间。构建输出写入独立临时目录，默认重放本组新模块。Python 只验证有限样例，所有全称结论以 Lean 证明为准。

## 来源

见[仓库许可](../../LICENSE)、[核心文件](shift/FastCoreSkeleton.lean)、[固定核文件](sparse/F12PairRules18.lean)和[讨论区中的二十态对照构造](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20764090)。保留了上游文件的作者和许可说明。
