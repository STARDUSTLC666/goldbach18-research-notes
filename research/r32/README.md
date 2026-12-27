# 18 态机研究记录 R32

**#9250 的完整构造、指定 R 起态机从空带永不重复、强哥德巴赫猜想均未解决。** 这里记录已核验的部分定理和可定位的失败原因。未申请正式判题或积分。

| 研究对象 | 本次结论 | 复验入口 |
| --- | --- | --- |
| [#9250 精确停机](shift/README.md) | 同一张 18 态表满足 20 步启动、单位 2 步停机和全部非双素数更新。所有双素数也走普通移位，空带第 39 步误停。另有对任意状态数成立的数对可达判据。 | [JoinedMachine](shift/JoinedMachine.lean) · [ShiftOrder](shift/ShiftOrder.lean) · [核验记录](shift/audit.txt) |
| [另一张 R 起态表](motion/README.md) | 任意整带上的原地闭路最短周期均为 2。在宽度 $m$ 内持续运动的时间有六次上界，超过时限必已进入摆动。空带还须独立排除 O 态读到 `110`。 | [AllCycles](motion/AllCycles.lean) · [DirectTrigger](motion/DirectTrigger.lean) · [TimeSix](motion/TimeSix.lean) |
| [强哥德巴赫联合筛](sieve/README.md) | 首次筛空深度若存在则至少为 1553。给出任意深度的末层容量上界和大偶数筛空所需的深层素数数目下界。 | [WeightedLoss](sieve/WeightedLoss.lean) · [源码包](sieve/sources.tar.xz) |

两张转移表分别以 X 和 R 起跑。#9250 要求停机输出，R 表考察重复构型。两者的正面结论不能合在一张表上。

## 复验

Linux x86-64，Lean 4.36.0，Mathlib 提交 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。在本目录使用锁定的 [Lake 配置](lake-manifest.json) 和 elan。已有同版工具链和绝对路径形式的 `LEAN_PATH` 可跳过缓存准备。

```bash
sha256sum -c SHA256SUMS
lake exe cache get
export LEAN_PATH="$(lake env printenv LEAN_PATH)"
export PATH="$(dirname "$(lake env which lean)"):$PATH"
bash check.sh shift
python3 shift/check-joined.py
bash check.sh motion
```

[check.sh](check.sh) 每次在新的临时目录编译，默认逐模块运行 `leanchecker`。`shift` 的 18 个模块均经 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 重新编译并重放。`motion` 保留了完整的导入链，共 145 个模块，含早期有限计算的证书。两个目录各自有 `order.txt`。筛法的完整导入链较大，另行打包，见[筛法复验](sieve/README.md)。所有有限试算只说明对应的输入范围。

## 来源

研究与 Lean 形式化使用了 OpenAI Codex 辅助。沿用 [本仓库许可](../../LICENSE)。感谢 [#9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 的讨论、Sesame7 的[提前余数判定](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20769045) 和 Google DeepMind [Cryptids](https://github.com/google-deepmind/cryptids) 的相关工作。具体代码来源见 [shift 目录](shift/README.md)。
