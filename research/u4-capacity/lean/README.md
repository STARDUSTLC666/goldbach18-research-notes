# U4 第十三版 Lean 复核包

[研究笔记与公式](../note.md) · [声明和 SHA-256 索引](../verification.json) · [现行题面](https://www.goldbach.tech/?lemma=L-sieve-parity-u4-beurling-capacity-obstruction&lang=zh)

本目录包含 94 个本地 Lean 研究模块，1,195 条定理声明含辅助引理。**没有现行 U4 整题证明。** 第十三版新增 19 个模块，59 条声明。默认脚本会核对上游项目源码，然后从源码重编本地模块，并逐条打印声明所依赖的公理。数学假设出现在定理陈述中，即使公理清单只有 Lean 常用的三项也仍需满足。

## 从哪些文件读起

| 问题 | 关键声明 | 文件 |
| --- | --- | --- |
| 现行题面如何冻结 | `SemiprimeReduction.Published` | [GoldbachCertificates.lean](GoldbachCertificates.lean) |
| 两边选取部分元素后怎样比较 | `PartialCover.cut` | [GoldbachContact.lean](GoldbachContact.lean) |
| 两张素数表至多覆盖多少 | `PartialCover.pair` | [GoldbachVisible.lean](GoldbachVisible.lean) |
| 何时能达到 U4 的量级 | `PartialCover.above` | [GoldbachAbove.lean](GoldbachAbove.lean) |
| 何时只计一次漏项 | `PartialCover.unique_bound` | [GoldbachUnique.lean](GoldbachUnique.lean) |
| 如何拆表并增加覆盖率 | `PartialCover.bisect`、`PartialCover.improve` | [GoldbachBisect.lean](GoldbachBisect.lean) 和 [GoldbachGain.lean](GoldbachGain.lean) |
| 条件分界如何证明 | `PartialCover.exact_threshold` | [GoldbachBoundary.lean](GoldbachBoundary.lean) |
| 每对素数至少删几个 | `OrientedRepair.minimum` | [GoldbachOrient.lean](GoldbachOrient.lean) |
| 少表示时保留哪些可能 | `OrientedRepair.alternative` | [GoldbachNearFull.lean](GoldbachNearFull.lean) |
| 表示数下界需要哪些假设 | `OrientedRepair.abundance`、`PartialCover.fixed_abundance` | [GoldbachAbundance.lean](GoldbachAbundance.lean) 和 [GoldbachHalf.lean](GoldbachHalf.lean) |

## 快速检查

下载本目录的所有文件，在此目录执行。需要 Python 3.10 或以上版本。`audit_half.py` 与上一级的有限检查相同，单独复制本目录也能复核。`audit_smooth.py` 会继续回放历版有限检查。

~~~bash
sha256sum -c SHA256SUMS
python3 -B audit_half.py
python3 -B audit_smooth.py
~~~

## 完整重编

依赖 [Goldbach 官方项目固定版本](https://github.com/CGandGameEngineLearner/goldbach-proofs/tree/08448dac710a863aaefa784b2b31b7838b6d70f4/lean)、Lean 4.36.0 和 Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。上游项目的代码及编译产物不随包分发。

在本目录记录 `U4_DIR`，然后进入已装好依赖的上游项目 `lean/` 目录运行。下列路径请换成本地检出目录。

~~~bash
U4_DIR="$PWD"
cd /path/to/goldbach-proofs/lean
python3 -B "$U4_DIR/verify_half.py" --jobs 2
~~~

脚本核对 [smooth-upstream.json](smooth-upstream.json) 内 317 个上游源码摘要，默认在临时目录重编上游模块和全部本地 Lean 文件。若已有该版本的可信编译产物，可添加 `--reuse-upstream /path/to/compiled`，路径下应有 `Conjectures` 子目录。当前发布使用了这种复用方式。若源码单独存放，可添加 `--source-dir /path/to/source`。已正确配置 `PATH`、`LEAN_PATH` 时可使用 `--use-lean-path`。请关闭 Python 的 `-O` 优化并保留断言。

[本地验证日志](half-verification.txt) 和 [公理清单](half-axioms.txt) 来自本次复核。新增模块另以 `leanchecker -v` 逐个重放。题面和公开提案的对照见上级笔记。官网私密题解、其他提案的单独证明、访问凭证及编译缓存均不在此目录。
