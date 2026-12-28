# TM18 研究 · R56

[手机逐步模拟](三种结局.html)　[三类接线](三分法.md)　[最优测试](tests.md)　[时间下界](越界下界.md)　[指定原机](flow.md)　[English](note.md)

**指定的 18 态 R 起态机从全零带出发是否永不重复，仍未解决。** [#9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 要求同一张表满足空带启动、所有数对更新、单位输出及精确停机。R56 既未找到完整的 18 态解，也未排除全部 18 态表。

## 1　只改一格，得到三种空带轨迹

取固定 11 行的 [18 态控制器](boot.md)。空带起态 F，数对入口 O，输出停机态 R。`C(p,q)` 的两段长度分别为 p+1 和 q+1，中间隔一个 0。`H(n)` 要求读 0，仅相对位置 −1 及 1 至 n 是 1。双素数输入应到 `C(p+q,2)`，其他非单位数对应到 `C(p−1,q+1)`。可以中途绕行。规则原文见 [Spec](base/FastCoreSkeleton.lean)。

在如下具体接线族中，余下七行读 1 时保留该位、右移、进入七行之一。读 0 只可用 0RO、0LC 或 0LP。对全部 $21^7=1\,801\,088\,541$ 张带状态名的表，**恰好 17,280 张**能对 $C(2,q)$ 从 q=2 到 9 逐一作出规定更新。每张都在第 32 步启动到 $C(2,2)$，每个单位输入用 6 步精确停机。按空带结局分成三组。

| 代表表 N1 | 表数 | 由 F 空带出发 | 10、11、13 三项中答对的项 |
|---|---:|---|---|
| 1RI | 5,760 | 第 1,160 步到 H(16) 并停机 | 无 |
| 1RL | 5,760 | 永不停机，任何两步的完整构型都不同 | 13 |
| 1RN | 5,760 | 第 1,520 步到 H(16) 并停机 | 10 |

三个代表只在 N1 的下一状态不同。全部 17,280 张都在 $C(2,11)$ 出错。通过前八例后，是否从 $C(2,13)$ 到达 $C(15,2)$ 就能判定空带运行是否永不重复。见[分类证明与代表表](三分法.md)、[表数](new/Roster56.lean)、[三等分](new/Split56.lean)、[13 判据](new/Probe56.lean)和[精确时钟](run.md)。手机演示可切换全部 5,760 组接线。

### 更广的有限控制读取器

允许读入阶段调用任意子程序，只要求每消费一格后恢复纸带，进入至多七个逻辑位置之一，且位置转移和末端判定只取决于当前逻辑位置。此时三种接受规律和 13 判据仍成立，**具体步数和表数**保留上面的接线前提。给定测试数上限，以下是保证排除这一类所有读取器所需的最小最大参数。每次测试都用首项为 2 的输入。

| 允许的测试数 | 最小的最大 q | 达到最优的 q |
|---:|---:|---|
| 2 | 121 | 61，121 |
| 3 | 35 | 9，29，35 |
| 4 | 25 | 5，6，13，25 |
| 5 | 13 | 3，5，9，10，13 |
| 6 或更多 | 11 | 3，5，7，9，10，11 |

最优两例唯一。一例无法保证排除。见[双向判据](new/KitExact56.lean)、[完整分类](new/KitOptimal56.lean)和[说明](tests.md)。[任意数对启动的终局](tail.md)给出三种语言在其他输入上的行为。

**构造线保留的可能性。** 七个空闲状态可以借用固定行、改写工作区、联合处理两段。只要不能把它约化成上述读取器，既有排除就不能直接套用。较宽的 [Joint56](new/Joint56.lean) 只要求真实启动和数对上下文的接口，成功时允许重分配两段长度，只需保留总和再进入合并回写。尚缺能实现真实判素的填法。

## 2　不限表结构的时间界

只假定数对更新、单位输出和输出停机，允许任意 k 态表。若 $p,q\ge2,\ r\ge1,\ s\ge2$，在 n 步从 $C(p,q)$ 到达总和更大的 $C(r,s)$，记 $D=p+q+3$。对每个自然数 m，

$$Dm\le n+4\sum_{0\le j<m}(m-j)k^j.$$

长度 j 的越界记录在这 D 条输入边界上至多出现 $4k^j$ 次。左、右两段均可单独计费。对固定 k，每条增加总和的路径都需要 $\Omega(D\log D)$ 步，包含所有规定的双素合并。18 态取 $m=5$ 时可直接排除总和至少 470,762 且只用 $4(p+q)+20$ 步完成的合并。见[证明细节与比较](越界下界.md)、[任意边界子集](new/LocalBound56.lean)、[两种排列](new/RiseMerge56.lean)和[实例](new/Challenge56.lean)。

普通更新也有独立下界。若 p 是素数、q 是合数，更新到 $C(p-1,q+1)$ 的步数 n 满足 $2n\ge q\lfloor\log_k\operatorname{minFac}(q)\rfloor$。已将单位输出阶段的时间剥离。还可以让一次连续下降经过任意多处超过指定线性倍数的素数位置。见[说明](seed.md)、[单步](new/SeedSharp56.lean)和[多处同时生效](new/SeedBatch56.lean)。

## 3　指定 R 起态原机

本支线直接分析原始转移表。R54 定义的六步信号至多出现一次，全程没有信号等价于无重复。若信号在绝对位置 k 出现，则对满足 $3x\le k$ 且 $\lfloor\log_2 x\rfloor\ge65536$ 的尺度，出现前必须有大批彼此不交的早期窗口，其状态与读取位同晚期窗口长时间一致，随后早段读 F0、晚段读 F1。两个尺度相差至少五倍时，四个完整窗口按小尺度早段、大尺度早段、大尺度晚段、小尺度晚段排列。这里比较的是局部观测，整条纸带可以不同。

只要前 3x 层成功，对任意固定自然数 B，当 x 超过依赖 B 的门槛时，跨越第 2x 到 3x 层的时间至少为 $\frac34 Bx^4\lfloor\log_2 x\rfloor$。门槛极大，条件仍与已有五次上界相容，**未排除首次信号**。见[原机细节](flow.md)、[跨尺度次序](new/FlowReverse56.lean)、[时钟](new/FlowScale56.lean)和[依赖审计](new/FlowAudit56.lean)。本节无须假定原机满足 #9250 的停机规则。

## 4　复验

本目录保留 R56 的全部 [97 个新增 Lean 模块](new/order.txt)，另收录 975 个编译所需的历史模块和对照源码。`base/` 含题目规格、二十态表与一条历史引理。`dependencies.tar.xz` 内只有按模块名平铺的 Lean 源码。[完整编译次序](order.txt)包括这两组文件。旧项目的其他内容未打包。

Lean 4.36.0，Mathlib `fc4f59e577feb1a4956671bc04ac18aaaf8cd842`。97 个新增模块均已在相同历史依赖缓存上[严格编译](logs/compile.log)和[逐模块内核重放](logs/kernel.log)。299 项公理查询只含 `propext`、`Classical.choice`、`Quot.sound` 的子集。独立复验时，从此目录执行下列命令。脚本在临时目录中编译历史源码及新增模块，并默认重放全部新增模块。需要 Bash、tar、xz、Python 3、elan 和足够的编译时间。

```bash
set -euo pipefail
sha256sum -c SHA256SUMS --quiet
lake exe cache get
lake env bash check.sh
```

也可单独做以下有限测试。最后一项需要 Node.js，检查手机演示的控制逻辑。手机页面请下载 [HTML](三种结局.html) 后离线打开。

```bash
python3 -B new/trace56.py | diff -u logs/examples56.txt -
python3 -B new/final56.py | diff -u logs/final56.txt -
python3 -B new/alt56.py | diff -u logs/alt56.txt -
python3 -B new/check20.py | diff -u logs/check20.txt -
node new/mobile56.cjs | diff -u logs/mobile.txt -
```

## 来源

[公开讨论](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)及 [Sesame7 的越界记录分析](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728)。历史依赖包括本仓库的早期研究与从 Google DeepMind Cryptids 改编的组件，保留来源及许可注记。另见 [控制器说明](boot.md)、[英文摘要](note.md)、[通用一元样本工具](../../tools/UnarySampleKit)及 [Apache 2.0 许可证](LICENSE)。研究整理使用 GPT-6 和 Codex。
