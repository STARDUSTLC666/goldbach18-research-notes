# R41 空带启动与改写反例

命名空间为 `Goldbach18.Mirror41`。证明沿用 `Shift41` 的角色及二符号无限纸带语义，成功事件为从 `blank q` 正步数到达 `pair s.qO 2 2`。下面各项均不要求角色互异。没有对成功运行的总步数设限。

## 十八个角色的排除

`Shift.no_blank18` 假设 `bj=true`、`w0` 停机，且 `u0` 停机或任选写位、方向后进入 `u,v,w` 之一。此时 `s.roles18` 中任意角色都无法由空带启动。该列表为 `A,M,G,H,I,L,F,B,K,N,X,z,O,Y,u,v,w,y`，不含 C。C 的零格完全自由，`bi` 也自由。

`ShiftTrace41` 用一个纸带位不匹配来证明每个中间构型不能提前成功。射线由对任意剩余时间的归纳证明。包括 `u0=1Rv` 的分支，经过 `v0,w1,y0,X0,O1,M0` 后进入 G 向左漂移。

## 两个极性都自由的四组接线

`Shift.no_blank_links` 要求 C0 停机以及 `s.familyLinks`。合法的 `(u0,w0)` 为

| u0 | w0 | 转回步数 |
|---|---|---|
| 0Lv | 0Lv | 6 |
| 0Lv | 1Lw | 4 |
| 0Lw | 1Lv | 4 |
| 0Lw | 1Lw | 4 |

结论覆盖上述 18 个角色及 C。一般接口 `Shift.no_blank_turn` 采用 `s.leftVW s.u`、`s.leftVW s.w`、C0 停机及 `s.turns t`、`t ≤ 6`。这里的 6 是一个局部回写动作的长度。由 `Twin33.growth`，开始回写时右侧全空，严格早于回写完成的构型都不能在相对位置 6 读到目标要求的 1。整个空带运行的其余部分由逐步推理、停机及无限漂移处理。

`family_no_blank` 和 `family_no_spec` 已对 `Family41.machine i j r` 的所有参数及全部 19 个起点、指定入口 12 证明排除。

## 删去局部条件的反例

`Lit.table i r` 由 `machine i false r` 仅将 u0 的写位改为 1 得到，`Lit.only_u0` 逐状态逐符号确定改动。C0 仍停机，u0、w0 都左移到 v 或 w。每组反例都从 Y 启动成功，`bi=false` 时还可从 H、L 启动。

| r | u0 | w0 | H 步数 | L 步数 | Y 步数 |
|---|---|---|---|---|---|
| 0 | 1Lv | 0Lv | 17 | 24 | 22 |
| 1 | 1Lv | 1Lw | 15 | 22 | 20 |
| 2 | 1Lw | 1Lv | 15 | 22 | 20 |
| 3 | 1Lw | 1Lw | 15 | 22 | 20 |

`Shift.bootH`、`Shift.bootL`、`Shift.bootY` 仅依赖相应极性与 `s.litTurn t`，给出第 `11+t`、`18+t`、`16+t` 步的精确构型。`Lit.counter` 与 `Lit.concrete` 给出具体实例。这些是启动见证，未断言最短时间或满足全部更新。将 `s.litTurn t` 的右尾取成 `false::r` 即得主线 `s.spill t` 的路径。
