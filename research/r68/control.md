# R68　R44 直接回写控制器的状态下界

沿用 R44 的 17 态数对表及其角色名，也参考了 [Sesame7 的另一张 17 态数对表](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20763445) 和 [STARDUSTLC666 的试除核](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20415064)。下界适用于下列固定接线和一个局部操作。Sesame7 的另一张表使用不同接线，不能直接套用。判素和数对更新证明来自 R44 与其所列上游。

**结论**　保留下表 31 格以及下述三格操作时，哪怕只要求从 C(1,6) 最终在任意配置停止，也至少需要 18 态。无需假设启动、正确输出、数对更新或步数上限。角色可以事先共用状态，证明会排除所有合并。此下界只针对这一族，17 态挑战仍未解决。

```text
A 1RA 1RK   B 0LM 0RB   C 0LP 1LC   D ??? 0RQ   E ??? 0LJ
F 0RF 1LM   G 0LG 1LH   H 0LH 0LI   I 0RA 1RL   J 1LP 1LJ
K 1RN 1RP   L 0RL 1RF   M 1LG ???   N 0RN 0RB   O 0RD 1RM
P 0RO 1LC   Q 1LE 1RQ
```

三格操作从 M 在首格读 111，须到达 B 在末格读 101，且中途不出这三格。这是 R44 的 Core.join 取左侧空串、右侧单个 1。有限纸带左右列表长之和不能下降，一旦越界就无法精确回到指定列表。这个局部条件比只要求无限带最终形状正确更强。

固定动作已经区分 134 对角色。若 D 与 M 合并，M1 只能是 0RQ。若 E 与 M 合并，M1 只能是 0LJ。这两种都在三格操作中越界。故全体 17 个角色互异。令 M1 仍指向内部角色，含缺指令共有 69 种选择。65 种越界、1 种重复、1 种无定义，只有 1RB 和 1RN 完成三格操作。

* 1RB 使 C(1,6) 在第 1、3 步得到相同配置。
* 1RN 使 C(1,6) 在第 907 步到达 N。以起点为 0，读头在 11，最右的 1 在 10。N0 为 0RN，因而一直右移。两条路径都不读 D0 或 E0。

因此 M1 需要转往新的第十八个角色。Lean 命名空间为 Goldbach18.Route68。Route68.lean 的 distinct 证明角色互异，Control68.lean 的 outside、minimum、shiftLower 分别给出 M1 目标限制、下界及对原 Shift 接口的推论。运行 python3 -B AuditControl68.py 可以独立核对局部分类和两个前缀。

**达到弱条件的下界**　Sharp68.lean 填入 D0=0LQ、E0=1LE、M1=1RR，新增 R0 无定义、R1=0RB。由于 R1 与 B1 相同，成对连续的 1 仍完成原来的局部操作。定理 rules 证明两条数对规则对所有 p,q≥2 成立。定理 unit 证明任意 C(1,q) 在第 2 步停机，但停机时 −2 位额外有一个 1，违反规定输出。sharp 证明在该接口下，数对更新加任意形状的单位停机可以在 18 态实现。没有主张空带启动。
