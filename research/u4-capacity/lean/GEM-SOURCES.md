# 例外集文献与数学工具核对

[本版结果](GEM.md) · [预选清单](GEM-LISTS.md) · [输入记录](gem-upstream.json) · [复核脚本](audit_gem.py)

## 选用哪种例外集

U4 的已有必要条件是 $R(N)\ll_C N(\log\log N)^2/(\log N)^3$，其中 $R$ 按顺序计数。它允许 $R(N)>0$。因此需要控制少表示的偶数。只证明“有一个素数对”的结果不能直接排除 U4 可行表。

| 来源 | 适用范围与本次处理 |
| --- | --- |
| Yafu Wang 的[目标定义](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/GoldbachT12/Endpoint/Targets.lean#L12-L30)、[统计与能量命题](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/GoldbachT12/B1/SumEndpointModel.lean#L42-L50)和[最终入口](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/b1/GoldbachB1/B1_Endpoint29_225.lean#L9-L12) | 少表示阈值是一个固定正数乘 $N/\log^2N$。指数 $29/225$，另带对数幂。对所有非空子集都有随阶数增长的能量估计。采用其定义与结论作为本地推导的前提。 |
| Andrew D. Droll 的[双筛代码](https://github.com/2batsloverandomartifactromps-dotcom/goldbach-frontier/blob/b9a1090c996159da138958e0939535a836e49d63/lean/Goldbach/Unconditional/DoubleSieve.lean#L141-L159) | 该入口的少表示阈值为 $1/768000$，对应任意指数 $\theta>83/641$。紧随其后的 $29/225$ 处理无表示问题。Wang 的另一个入口解决了直接移用时的阈值差异。 |
| Alpha Squared Labs 的[加权少表示定理](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/FromGRH.lean#L13-L17) | 主项的 $49/100$ 为门槛，指数 $69/200+\varepsilon$。用 $\sum_{p+q=N}\log p\log q\le R(N)\log^2N$ 和[奇异级数正下界](https://github.com/alpha-squared-labs/Lean-Goldbach/blob/a6bda044bbd8c179aca1031c19e93a379beed934/LeanGoldbach/SingularSeries.lean#L250-L252)即可涵盖 U4。未导入其 Lean 模块。 |
| Huixi Li 与 Zhixin Liu 的[预印本](https://arxiv.org/pdf/2610.26756#page=3) | 第 1 定理、命题 4.1 和第 73 页的平方和论证可以用于少表示。假设原始狄利克雷零点统一满足 $\Re s\le\Theta<11/12$。该路线只用于交叉检查。 |
| Pintz 与 Althöfer 的[预印本](https://arxiv.org/pdf/2610.15559#page=3) | 在共同固定无零半平面下，第 1 定理的主弧、次弧论证给出 $7/12+\varepsilon$ 的备选路线。沿用主弧正下界时只需总加权表示数为 $o(X)$。 |
| Matomäki、Radziwiłł 与 Tao 的[第 1.3(iv) 定理](https://arxiv.org/pdf/1707.01315#page=8) | 短区间平均渐近式。可独立使用，见下文。 |
| [OpenAI 第 003 项](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/003.md)及[第 384 项](https://github.com/openai/math/blob/a2bbc6fd79ca59f967fa6599169d1e688ca75185/lean/docs/384.md) | 第 003 项统一 $7/8$ 的陈述满足 Li–Liu 所需的严格不等式。另一个仅给 $11/12$ 的版本单独不够。第 384 项还涉及本原特征的广义黎曼猜想。本版没有导入这些零点定理。 |

[Wang 上游核验记录](https://github.com/wangyafu/goldbach-endpoint-29-225/blob/007273247fef2a136d81eb41de5fb57f10d94e2c/docs/FORMALIZATION_STATUS.md)说明了 $29/225$ 的编译和依赖范围。其[作者页面](https://hexagonmath.org/users/user_d8decea2-bc99-46df-b841-cfca449a8d8e)还报告 $3087/25000$ 的解析路线。上游区分了这条路线和已给出完整 Lean 入口的 $29/225$。本版没有把更小的指数列为已验结论。

## 两个可以独立复查的推论

**短区间。** 固定 $A>0$、$0<\varepsilon<1/2$，取 $X^{8/33+\varepsilon}\le H\le X^{1-\varepsilon}$。引用 Matomäki、Radziwiłł 与 Tao 的定理，在 $[X,X+H]$ 中除 $O_{A,\varepsilon}(H/\log^A X)$ 个整数外，$\sum_m\Lambda(m)\Lambda(N-m)=\mathfrak S(N)N+O(X/\log^A X)$。对偶数，奇异级数有绝对正下界。任一端为高次素数幂的贡献至多 $O(\sqrt X\log^3 X)$，剩余项至多为 $R(N)\log^2N$。故对充分大 $X$，整个区间中存在 U4 可行表的偶数也只有 $O_{A,\varepsilon}(H/\log^A X)$ 个。把 $A$ 换成 $A+B$，即可同时对每个 $q\le\log^B X$ 的任一剩余类得到 $O_{A,B,\varepsilon}(H/(q\log^A X))$。这一推导没有使用 Wang 的能量输入。

**加权平方和。** 在 Li–Liu 的假设下，取其固定权 $0\le w\le1$。在 $X/2\le n\le X$ 内，偶数的主弧系数绝对值至少为 $c_wX$。若 $n$ 上有可行表，加权素数对系数不超过 $R(n)\log^2 X=o_C(X)$。三角不等式给出次弧系数绝对值至少 $c_wX/2$。用[原文第 73 页](https://arxiv.org/pdf/2610.26756#page=73)的 Bessel 平方和与第 1 定理的 $X^{5/2}\log^{100}X$ 上界，得到候选数 $O_{C,\Theta}(\sqrt X\log^{100}X)$。这个推导和短区间推导均为纸面校核，没有纳入 Lean 定理数。

## 到底核对了什么

- 上游版本固定为 `007273247fef2a136d81eb41de5fb57f10d94e2c`。从 Git 对象中校验 8 份文件，对照 [10 个定义](GoldbachGemInput.lean)。其中包括对数尺度、能量、素数对数、自然数到整数的嵌入、低表示集合、无表示集合、下四分之一区间、增长窗口、能量下界和总命题。保留[上游许可](gem-Wang-LICENSE.txt)。
- 从这些定义恢复原命名空间，在本地 Lean 4.36.0 用 `rfl` 检查两种总命题对任意指数都是定义相等的。随后以变量 `h` 代表上游命题，检查可直接将它传给 `GemBounds.towards_one`。
- 上游版本为 Lean 4.33.1。本地没有导入该版本的编译对象，也没有把上游证明当成新增公理。依赖总命题的本地结果仍有显式前提。上一版已选用的 35 份 OpenAI 数学源码继续按[原有范围](OPENAI-REVIEW.md)验证。

## 复核方法

解压复核包，在包的根目录使用 Python 3.11 或以上版本，保持断言开启。前两条仅需标准库。

```powershell
py -3.13 -B lean/verify_gem.py --static
py -3.13 -B lean/audit_gem.py
```

若已有包含指定提交的 Wang 仓库，再运行 `py -3.13 -B lean/audit_gem.py --wang 路径`。本地编译对象可在 `LEAN_PATH` 找到时，另加 `--typecheck` 即可核对上述定义相等。运行完整编译与内核复核需要先在兼容的 Mathlib 工程中准备好 Lean 4.36.0 及[指定的 Mathlib 版本](gem-verification.txt)，再用 `py -3.13 -B 复核包路径/lean/verify_gem.py --kernel`。
