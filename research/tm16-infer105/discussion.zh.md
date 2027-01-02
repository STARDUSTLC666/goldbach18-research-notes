### Pair16 的五段记录能确定哪些 16 态机表？

接上 [R100](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20875217)，补充一项能直接筛选改表方案的 Lean 结果。由 STARDUSTLC666 与 OpenAI Codex 完成，沿用 [dukedomlyx 与 OpenAI Codex 的 17 态验收表及试除证明](https://github.com/CGandGameEngineLearner/goldbach-proofs/commit/18907f35d5d7f9b31c3ae4941987166c03a012dc)。[16 态空带真停机题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach16-blank-search)仍待解决。

取 [R101 的 Pair16](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-pair101)，在位置 7、9 各写一个 1，从 A 和原点出发。输入 11 是一个可实际触发耗尽的奇数。保持以下区间的读入、写入和方向，不限定控制状态。

```text
[0,72)  [350,398)  [880,896)  [1207,1234)  [1376,1434)
```

t 表示已执行的普通指令数。最后一项 t=1433 是读 0 时停机。合计 220 个正常动作加一次缺项。五段可以独立测试。

- **恰好九张表。** 允许任意改写整表。16 态时，重命名后只剩 D0、M0 的后继分别在 A、C、N 中任选。编号按 [table0.txt](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-infer105/table0.txt)。九张表都能执行这次完整试验。
- **空带限制。** 九张表在任意空带初态、任意可达时刻，只要读头下或右方出现一个 1，它就是全带唯一的 1。若真停机，最多走 3 步。故想从空带生成左右各有一块的数对，或在读头右侧放两个标记，至少要打破上述记录中的一项。
- **17 态达界。** 同一张验收表从状态 13 复现整次试验，从状态 0 和空带出发第 177 步到达 (6,2)。只有加上保留五段记录这个条件，才得到这里的 17 态下界。

[完整结果与复算脚本](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-infer105) · [精确界与官网时界](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-infer105/src/Exact105.lean) · [内核重放](https://github.com/STARDUSTLC666/goldbach18-research-notes/blob/main/research/tm16-infer105/logs/modules.log)

另附前几轮结果。[R104 双标记判定](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-switch104) 给出任意 n≥4 的单行判定和最优素数对。[R104 关于 Quick16 的 200 步界](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm16-forced104) 沿用 [NidoSen 的机表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20942415)，允许任意预写纸带。[Gate17 的 Lean 证明](https://github.com/STARDUSTLC666/goldbach18-research-notes/tree/main/research/tm17-quickgate103b) 可与 [CannonWWW 的状态复用测试](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/15484#discussioncomment-20998156) 对照。
