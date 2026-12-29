# R89 · Hatch17 用三枚标记搜索一行，用五枚标记计数

这张[十七态二符号表](table.txt)只有 J 读 0 时无转移。对任意整数 n≥4，预先在纸带上写入三个 1 即可搜索 n 的所有候选和式。再放两个 1 并进行两次计时，就能准确数出全部有序素数表示。整组结果适用于奇数与偶数，也覆盖 n=4 时的 2+2。

**范围**　[十七态全零带题](https://www.goldbach.tech/?lang=zh&lemma=L-goldbach-tm-goldbach17-blank-search)仍然开放。下面的搜索需要预写输入。A 从全零带出发会一直右扫，D 从全零带出发会无限计数。这里没有从全零带自主生成下一行的机制。计时差由外部读取。

## 怎样直接试跑

起态 A，读头初始坐标 0，向右为正。下表列出所有为 1 的位置，其余均为 0。停机时间是进入无转移配置之前已经完成的步数，未定义指令不计一步。

| 输入 | 写入 1 的位置 | 结果 |
| --- | --- | --- |
| 三标记 | n−2，n+1，n+2 | 无表示时真停，有表示时保留右项最小的那一对并开始无界计数 |
| 五标记，第一次 | 在三标记基础上加 n+5，n+8 | 真停，记为 t₄ |
| 五标记，第二次 | 在三标记基础上加 n+5，n+10 | 真停，记为 t₆ |

**t₆ − t₄ = 50 × 有序表示数。** 两次计时只需把最右一枚标记向右移两格。若两次用时相同，n 就没有素数表示。若 p≠q，(p,q) 和 (q,p) 分别计入，(p,p) 只计一次。

例如 n=24 时，两次都先写入坐标 22、25、26、29，再分别写入 32 或 34。[独立模拟](logs/audit.log)得到 42145 步和 42445 步，时间差 300 步，对应 6 个有序表示。n=11 时两次都是 1957 步，对应 0 个表示。

* [HatchBoot.sparseView](src/HatchBoot.lean) 和 [HatchProbe.fiveView](src/HatchProbe.lean) 给出头相对坐标的精确等式。[HatchProgram.three](src/HatchProgram.lean) 同时刻画三标记下何时真停、何时全部时刻的配置两两不同。
* [HatchProbe.fiveTimes、fiveExact](src/HatchProbe.lean) 分别给出两次停机时间的存在性，以及任取实际停机时间都满足的差值和严格不等式判据。
* [HatchStats.mem、nodup、fivePairCount](src/HatchStats.lean) 对显式列表证明成员恰好是所有有序素数表示，且无重复。时间差精确等于该列表长度的 50 倍。

## 运算原理

本表改变了 R85 Next17 的中间读写。R88 保留 322 步读写动作的限制仍然适用原来的记录。这里在试除核中改用 x=1，分隔候选的两个数时用连续的两个 0。D 读 1 同时负责检测合数和向左回扫。回退结束时经 E 读 1 进入 J。若还有候选，J 读 1 的动作等同于 M 读 1。最后一个候选失败后 J 读到 0，执行立即结束。

从 (p,q)=(n−2,2) 开始，先试 p。若 p 是素数再试 q。任何一个是合数就变成 (p−1,q+1)。[HatchRow](src/HatchRow.lean) 证明有解时第一次成功的 q 最小，左右两项分别以 p+1 和 q+1 个 1 保留，读头在右边首个 0 上，状态 D。无解时最终到达 (1,n−1) 的 J0。两侧可有任意附加数据，回退时间由 [HatchReturn](src/HatchReturn.lean) 给出。

五标记版本在双素数后接着测试额外的合数 j。只需把这段的首尾两个 1 写好，遇到第一对素数时机器会补齐中间空格，用时等于扫描已填满的同长块。每次这个额外测试都失败，机器因此继续遍历余下候选。所有双素数都为总用时贡献同样的附加项。这个附加项含有进入、试除、回扫三个部分，j=4 时为 44 步，j=6 时为 94 步。其他操作的时间在两次实验之间相同。详见 [HatchCount.fullRow](src/HatchCount.lean) 和 [HatchProbe.probeStop](src/HatchProbe.lean)。

## 二进制进位、延时与有限队列

D 位于全零右半带的起点时，每个二进制位占两格，最低位在 +3，依次为 +5、+7 等。一次进位越过 k 个连续低位 1，用时 6(k+1) 步。[HatchCarry](src/HatchCarry.lean) 和 [HatchBlank.mask](src/HatchBlank.lean) 证明，任意有限字表示的整数 m 都会在 12m−6·popcount(m) 步后写出，此时回到 D，左侧记录保持不变。[HatchLive.fresh](src/HatchLive.lean) 证明整条轨迹没有重复配置。若右侧只有 +2k+4 格有一枚标记，[HatchProgram.oneTime](src/HatchProgram.lean) 给出真停时间 24·2^k−4k−9。

从 D 读 0 开始，可在右侧依次拼接有限多个块。每个块编码一个参数 k≥0 和一个待测数 n≥4。

```text
0^(2k+3) 1^(n−2) 00 1 0
```

块的最后一个 0 是成功后的 D 读头位置。下一个块紧跟其后。[HatchProgram.queue、firstFailure](src/HatchProgram.lean) 证明机器在第一个无表示的块真停，之前每一块的首个表示都保留在左侧。若所有块都有表示，机器在末尾进入无重复的计数轨迹。

每次候选失败，左侧交错标记先被抹去，再由进位机制重新生成。与 k=0 相比，每次回退精确多用 12(2^k−1) 步。给单个块的末尾再接一次 k=0 的单标记停机输入，分别用 k=0 和 k=1 编码该块。由 [HatchStats.readFirst](src/HatchStats.lean)，两次都真停，后一次减前一次的步数为 20+12d。有表示时 d 是最小右素数减 2，无表示时 d=n−3。成功时 d≤n−4，所以两种结果可区分。

## 复核

使用 Lean 4.36.0 和配套 Mathlib，将依赖的绝对路径加入 LEAN_PATH 后在本目录运行

```sh
sha256sum --quiet -c SHA256SUMS
bash check.sh
python3 -B audit.py | diff -u logs/audit.log -
```

[检查脚本](check.sh) 在新建的临时目录中按[顺序](order.txt)逐一严格编译和调用 leanchecker。前六个模块复用此前的带语义、算术和试除核，后十一个模块为本次工作。详见[回放记录](logs/check.log)、[来源说明](NOTICE)和[许可证](LICENSE)。

[模拟器](audit.py) 仅从表文件读取转移，独立逐步模拟并核对计时、纸带和读头位置。[样例输出](logs/audit.log) 包括 n=4 到 28、若干有限队列、单标记计时和前 4097 个二进制字。Lean 证明不依赖这份脚本。
