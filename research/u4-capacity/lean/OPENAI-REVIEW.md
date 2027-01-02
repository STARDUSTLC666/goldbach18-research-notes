# OpenAI 数学仓库里哪些结论能用于 U4

[本版证明](PRISM.md) · [35 份上游源码的校验值](prism-openai-SHA256SUMS) · [构建脚本](verify_prism.py)

本次固定 [openai/math 的提交 a2bbc6f](https://github.com/openai/math/tree/a2bbc6fd79ca59f967fa6599169d1e688ca75185)。该版本的[总说明](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md)列出 386 组、821 篇文稿，验证进度各不相同。我筛查目录后，按 U4 需要的量词、权重、模数范围选读相关内容，重点读了 013 的加法大筛与中心化分解。只对下文列出的有限依赖重新编译和回放。

## 1. 为什么选 013

[013 的最终命题](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/013.md)是 Ostmann 的逆哥德巴赫问题。若两个非负整数集各至少有两个元素，则它们的和集与素数集相差无穷多个元素。U4 固定一个偶数 $N$，只禁止一次替换后的集合出现和为 $N$ 的数对，而允许和集在其他位置任意变化。由 013 的最终命题得不到 U4 所需的基数界。

可迁移的内容在[论文第 5 节](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/the-additive-indecomposability-of-the-primes-September-24-2026/build/sections/05-supply.tex#L90-L180)。一个集合在各素数上有已知的局部支撑时，可以把加法频率的平方和分解成多个非负项。每个项只测量指定的一组素数上同时出现的偏差。再让同一个项出现在许多更大的模数中，用大筛控制总量。

| 在上游定位到的结论 | 本版怎样使用 |
| --- | --- |
| [publishedAdditiveLargeSieve](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Ostmann/Preliminaries/AdditiveSieveProof.lean#L59) | [PrismRows.large](GoldbachPrismRows.lean) 对区间内集合的指示函数使用有限大筛。进一步把具有相同最小素因子的合数除以这个因子，再估计短区间。 |
| [primitiveEnergy_centered_expansion](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Ostmann/Supply/CenteredPrimitiveEnergy.lean#L109) | [PrismLift.expansion](GoldbachPrismLift.lean) 取每个素数的所有非零余数为局部支撑。[PrismSpectrum.coordinate](GoldbachPrismSpectrum.lean) 把中心化投影换成 U4 检验的特征乘积。 |

### 原文在哪一步需要改动

[原文的两列](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/the-additive-indecomposability-of-the-primes-September-24-2026/build/sections/05-supply.tex#L44-L66)分别落在互补的局部支撑内。设一个支撑的相对大小为 $\sigma_p$，局部因子为 $\kappa_p=(1-\sigma_p)/\sigma_p$。论文用对 $\kappa_p$ 和倒数的联合控制，找出许多乘积不太小的补充因子。

U4 的被删大素数和补入的大素因子合数在小模数上都避开零。两列可同时采用的支撑大小均为 $p-1$，因而 $\kappa_p=1/(p-1)$。对无平方因子的 $u$，乘积恰为 $1/\varphi(u)$。照搬互补支撑的估计会丢失所需的下界。

本版用[按不同素因子的乘积归组](GoldbachPrismMass.lean)证明

$$
\sum_{\substack{u\le Z,\ u\ {\rm squarefree}\\(u,t)=1}}
\frac1{\varphi(u)}
\ \ge\ \frac{\varphi(t)}t\log(Z+1).
$$

这里的 $\varphi(t)/t$ 恰好把原分解中的 $t$ 变成乘法特征正交关系需要的 $\varphi(t)$。第二个节省来自按最小素因子分行。两步缺一时，直接对长度 $N$ 的原集合用大筛会得到过大的上界。完整推导和常数见[本版证明](PRISM.md)。

## 2. 其他候选与 U4 的差距

| 线索 | 核对后的适用范围 |
| --- | --- |
| [007 两点相关](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/TwoPointCorrelations/FinalMain.lean#L10) | Liouville 的对数节省先固定两个正斜率仿射式，后选常数。$n,N-n$ 的第二个斜率为负且截距随 $N$ 变化。另一个消去结论要求有界乘法函数，任意删除集的指示函数不满足这个前提。 |
| [光滑移位素数与欧拉函数原像](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/Weighted-Dilation-Graphs-Smooth-Shifted-Primes-and-Totient-Fibers-September-24-2026/build/sections/00-introduction.tex) | 提供许多 $p-1$ 光滑的素数。固定 $N$ 时要处理 $N-p$，还要覆盖可能有偏的任意 $D$。从特定移位下的存在性到这一致结论仍缺一步。 |
| [012 连续整数的最大素因子](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/012.md) | 联合 Dickman 规律描述 $n,n+1$ 的自然密度。U4 需要控制每个充分大的偶数和给定替换，平均密度无法直接替代。 |
| [021 Jacobsthal 函数](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/021.md) · [迭代对数界](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Jacobsthal/Conclusions/IteratedLogBound.lean) | [论文的剩余数下界](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/preprints/A-quadratic-bound-for-Jacobsthals-function-September-25-2026/build/sections/introduction.tex#L144-L154)允许每个素数避开一个指定余数。若同时筛 $n$ 和 $N-n$，通常要避开 $0,N\bmod p$ 两个余数，且还需控制素数权重。 |
| [159 等差数列](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/159.md) · [182 平方差](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/182.md) | 159 在该说明页选择了倒数和发散的定性推论。182 所列结论是无非零平方差集合的幂次节省。不能把相关论文的所有定量推广都算作已核验输入。此前项目的不同用途见 [SHIFT](SHIFT.md) 和 [QUOTA](QUOTA.md)。 |
| [384 原始 Dirichlet 特征的零点陈述](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/ExtendedRiemannHypothesis/FormalConjectures.lean#L179) · [389 系列](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/389.md) | 查看了相关陈述及 384 的证明入口，未独立重放两组工程。即便给出逐特征上界，还需要带符号的整体相关估计。项目[第二十五版](TRACE.md)具体分析了对每一项先取绝对值的损失。本版没有使用 GRH。 |

## 3. 怎样区分命题、证明和复核结果

1. 先读 `lean/docs` 对范围的说明。[挑战文件](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/OstmannComplete.lean)中的 `sorry` 用于给出比较目标。[同名 JSON](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/ComparatorChallenges/OstmannComplete.json)把目标指向证明模块，不能拿挑战文件代替证明。
2. 从上述两条有限结论追踪 `OAI` 导入，只取到达它们需要的 35 份文件。逐份核对原始字节的 Git 对象与 SHA-256。没有导入 Ostmann 最终结论、零点猜想或其他系列的主定理。
3. 上游[工具链](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/lean-toolchain)为 Lean 4.34.1。本项目用 4.36.0。脚本按依赖次序将这 35 份文件置于各自的 `section`，以 `import Mathlib` 代替原导入。本地 U4 源码检查限制局部记号和加法封闭字段的写法，因此在 [CenteredProjection](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/OAI/NumberTheory/Ostmann/Supply/CenteredProjection.lean) 中把 `H` 的五处引用展开，并将子模的命名字段写法换成位置构造子。脚本检查替换次数，保留原证明步骤。原始输入不作修改。
4. 此次在上述环境重编译合并模块，对 142 个上游定理声明逐一检查公理依赖，并用 `leanchecker` 回放模块。只验证了这条依赖链。没有对 35 份文件分别执行上游 Lake 构建，也没有复核整座仓库。

上游源码来自 OpenAI 的 [openai/math](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/README.md)，按其 [Apache 2.0 许可证](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/LICENSE)使用。研究分支提供逐文件校验值和转换脚本。离线包另附这 35 份未改动的原始文件及上游许可证。
