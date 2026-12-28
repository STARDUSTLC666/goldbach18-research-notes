# Bridge17 的 reverse 表会在某些合法换行后失去搜索能力

[ReverseRows](src/ReverseRows.lean) 证明，对任意给定的下界，都有一个更大的素数 p，使总和 p+5 按右项从 2 起递增时最先遇到的分解是 (p,5)。从这对数的标准入口开始，十步复位后的偶数试除会将程序送入一个无法恢复的分支。结论对四个空槽的所有填法同时成立，右端所需的两个 0 后可接任意有限串。左端取空串。

这个障碍只适用于 R79 [BridgeCore](src/BridgeCore.lean) 的 `Slots.reverse`，且假定从所述入口运行。它没有断言这些入口从空带可达，也没有排除其他 17 态表。

## 为什么延长运行时间没有帮助

1. 取 p ≡ 1 (mod 6) 且 p ≥ 7。这样的素数任意大。左项 p+3 是大于 2 的偶数，p+2 可被 3 整除，右项 4 自身为合数。所以首个素数对确为 (p,5)。这一步用 Mathlib 的算术级数素数定理。
2. [BridgeStep](src/BridgeStep.lean) 将成功配置改成对 n=p+5 的试除，除数上限是 4。因为 3 整除 n，输出 a 满足 2≤a≤3，其中 a+1 是找到的最大允许因数。
3. [ReverseLock](src/ReverseLock.lean) 对任意 a≥2、n≥a+3 成立。合数出口 `gate n a [] r` 后的前七条指令固定为 `D0 C0 E1 J0 O0 C0 E0`，全程没有使用空槽。到达 B 读 1 时，左边只有一个孤立标记，紧邻的左格为 0。
4. [SharedLeft](src/SharedLeft.lean) 将 [BoundaryLeft](src/BoundaryLeft.lean) 的归纳不变量推广到任意共享 B、F、G、H、I、L、M 七行的表。以上配置永远有后继，无法回到 D。每次处于 B 时，负半轴上的所有 1 都在一个连续块内。标准试除入口左侧必有两个被 0 隔开的标记，因而也不会再出现。

`reverseRows` 的量词次序保证 p 的选择独立于全部空槽。`nextLocked` 还适用于任意素数对 (p,q)，只需 p+q 为偶数并含有 3 到 q−1 范围内的因数。

## 复核

使用 Lean 4.36.0 和 Mathlib 修订 `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。将编译好的 Mathlib 与依赖加入 LEAN_PATH，令 PATH 包含 lean 和 leanchecker。在本目录执行

```sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
```

脚本在临时目录重编 17 个模块，逐个重放内核。见[重放记录](logs/check.log)和[来源说明](NOTICE)。
