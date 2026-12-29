# 17 态空带搜索已验收 · 停机时如何读出最小反例

[官网题页](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search) · [正式验收提交](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc) · [原始源码及致谢](https://github.com/CGandGameEngineLearner/goldbach-proofs/blob/18907f35d5d7f9b31c3ae4941987166c03a012dc/lean/Conjectures/Goldbach/TmGoldbach17BlankSearch.lean#L4-L22) · [讨论 #15484](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484)

**官方解答由 dukedomlyx 与 OpenAI Codex 完成。** 题目 `L-goldbach-tm-goldbach17-blank-search` 已正式验收。原文列举本仓库 R85–R89 的 Next17、Queue16、Ribbon14、Cut 为思路来源，并说明机表与证明由作者为这次搜索构造。本目录保留作者的[原文件](src/TmGoldbach17BlankSearch.lean)，另列本仓库新增的检验与推论。[来源和许可证](NOTICE)。

## 官网结论与复核

这张固定表有 17 个工作态、两个符号。它从状态 C（编号 0）和全零双向带启动。唯一缺省动作是 O（编号 14）读 0。停机当且仅当存在大于等于 4 的偶数不能表示成两个素数之和。若执行 t 个动作后停机，则有反例 n ≤ 2t+4。有没有反例仍然未知。

[OfficialGoal.lean](src/OfficialGoal.lean) 直接用验收定理证明[原始 PublicGoal](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/a28afb61bb0fdf23d818cda5a0ce1b83d33f757a/research/tm17-long/src/Target17.lean) 的命题，同时核对具体机表和唯一停机格。官网 [API](https://www.goldbach.tech/api/task?lemma=L-goldbach-tm-goldbach17-blank-search) 在 2026-12-29 08:24 UTC 复核时已标记 `proved=true`、`resolved=true`，验收数为 1。官网题面、原始目标和验收定理的命题一致。

### 机器怎样运作

1. 空带第 177 步到达 (6,2)，开始检查 8。4 和 6 由 2+2 与 3+3 单独处理。
2. 行首为 (n−2,2)。左项为合数时左减一，左素右合时左减二。后一种情形跳过的偶数左项无法给出本行的分解。试到左项 3 且右试除失败，就会到达 O0。
3. B 扫到 0 后，C 查看左邻。读 1 启动普通试除，读 0 则可在两次试除都成功后执行换行。机器复用模 2 计数，借奇素数的奇性从 (p,q) 到达 (p+q,2)，完整恢复新一行的搜索范围。C0 也负责空带启动。

## 本仓库新增的 Lean 结论

令读头所在格的相对坐标为 0。[TM17.RowClock.decode](src/Decode17.lean) 证明若机器在时刻 t 停机，定义 n 为最小偶数反例，则

* 状态为 O，恰好在 **2 ≤ i < n** 的格子上有 1，其他格子全为 0。因此读出连续段的长度再加 2 就得到 n。
* **n² + 672 ≤ 4t**。这个必要条件强化了官网对这张表的停机时间要求。
* 对每个 n ≥ 4，[exactly](src/Decode17.lean) 证明轨迹出现上述输出配置当且仅当 n 是最小偶数反例。

[TM17.RowClock.charge](src/RowClock.lean) 从每行开头的 B、C 和 G 左扫得到成本。自第 m 行行首算起，前 m−2 步内无法到达下一行首或失败配置。每个实际检查的偶数 m 至少耗费 m−1 步。将 8、10、…、n 的费用和启动用的 177 步相加即得二次界。[TM17.RowClock.firstBad](src/LeastOutput.lean) 对剩余停机时间作强归纳，把每行的有解证明保留下来，从而排除更小的反例。

## 复现

在 Lean 4.36.0 下使用匹配的 Mathlib，设置好 `LEAN_PATH` 后执行

~~~bash
sha256sum -c SHA256SUMS
bash check.sh
python3 -B audit.py
~~~

[核验日志](logs/check.log) 包含严格编译、逐模块 `leanchecker` 重放及公理清单。[独立复算](audit.py) 直接从源码读取动作，在绝对坐标上逐步模拟。第 98 行先后经过 (89,9)、(83,15)、(79,19)，第 15,219,061 步到达 100 行。[有限运行日志](logs/audit.log) 用于防止抄错表。所有全称结论均由 Lean 证明。
