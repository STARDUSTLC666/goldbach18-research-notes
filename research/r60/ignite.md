# R60 追加　仅改一个旧动作，恢复空带启动

**在本轮 17 态表上增加一行，保留数对入口，修复空带启动至少需要改一个旧动作，改一个就足够。** 限于这张表与该接口。恢复后仍只连续正确到 24，未解决 #9250。

## 最少改动的构造

沿用 `Compact60` 原编号 A 至 Q，增加 R。F 起步，O 进入数对，A 停机。旧表仅将 B0 从 0LF 改为 0RR。下表每行依次是读零与读一。

```
A --- 1RB   B 0RR 1RG   C 0LP 1LC   D 0LF 0RQ   E 0RO 0LJ   F 1LQ 0LD
G 0RO 0RH   H 0LK 1RI   I 0LJ 1RH   J 1LP 1LJ   K 1RP 1LL   L 1RN 1LM
M 1RN 1LK   N 0RO 1RN   O 0RD 1RA   P 0RO 1LC   Q 1LE 1RQ   R 1RK 1LD
```

关键是让 B 在两枚 1 之后读到分隔零时再向右看一格。

* 空带运行由 F、Q、E 写好两个 1 并返回 O。分隔零右边仍为零，R0 和 K0 连写两个 1。P0 令 O 落在右端空白区，随后借用合并与普通更新的共用路径，从 F 算起第 31 步达到 C(2,2)。
* 对单位输入，右边已经是次块的首个 1。R1 保留这个 1 并向左退回，D0 在分隔零上接回原有 F 分支。共十步恰好到 H(q+1)，对任意 q 成立。
* 两个参数都至少为 2 时，首三格进入检测的线路经过 B1。G 至 N 的联合筛保留。与 R57 相同，任意双素数可达合并目标，双参数各在 2 至 24 时所有更新均正确，C(2,25) 仍永远到不了 C(1,26)。

[IgniteOne60](new/IgniteOne60.lean) 的 `boot`、`boundary`、`terminal`、`allPrimes`、`maxWindow` 验证以上结果，命名空间为 `Goldbach18.OneRepair60`。[IgniteDelta60](new/IgniteDelta60.lean) 的 `onlyB0` 直接对照旧表，唯一有别的旧动作正是 B0。

## 零改动不够

[IgniteFixed60](new/IgniteFixed60.lean) 的 `appendFails` 允许任意单射重新编号、任意起态和任意新增行，要求旧行所有动作不变，目标为原入口的 C(2,2)。从旧状态起步始终在原机中，R60 已经排除空带启动。从新状态起步，若首步进入旧机，留下零个或一个标记，也已被排除。若新状态读零后返回自己，就朝一个方向不断读到新零，永远进不了旧状态。还有首步即停的情形。由此得到零改动的不可能性。`zeroFails` 专门给出保留原编号的版本。

## 另一种修复，留下一个自由动作

[IgniteCore60](new/IgniteCore60.lean)、[IgniteWheel60](new/IgniteWheel60.lean)、[IgniteExact60](new/IgniteExact60.lean) 在 `Goldbach18.Ignite60` 中给出另一族 18 态表。从 17 态表出发，B0 不变，E0 改为 1LH，复用 H0 和 K0 启动。F1 与新增 R1 选 1LR、0RO 时单位分支六步，选 0LR、0RJ 时八步。R0 任取一个动作，甚至可未定义。两种接线均从 F 在 32 步到达 C(2,2)，同样连续正确至 24。单改动方案节省一个旧动作和一步启动，这一族则在单位输入上更快。

## 有限候选搜索

[IgnitePatch60.cpp](new/IgnitePatch60.cpp) 只搜索单格重定向至 R 的候选。保留 A0，另 33 个旧动作任选一个，写位和方向各两种，R 的两个动作各有 73 种。共 703428 张表。使用 64 格带窗，读头从 24 起，单位 C(1,2) 限 64 步，C(2,2) 合并及空带启动各限 128 步。程序找到 86 张通过这三项的表，并未证明其余输入。复算可用 `g++ -O3 -std=c++17 new/IgnitePatch60.cpp -o /tmp/ignite60 && /tmp/ignite60`。最优性和所列构造由 Lean 单独证明，不依赖这一搜索。
