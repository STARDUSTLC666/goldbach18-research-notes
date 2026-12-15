# Goldbach 18-State Turing Machine Research Notes (`L-goldbach-tm-goldbach18-behavior-challenge`)

> **范围声明 / Scope Disclaimer**
> 本仓库为 [CGandGameEngineLearner/goldbach-proofs](https://github.com/CGandGameEngineLearner/goldbach-proofs) 开放挑战 `L-goldbach-tm-goldbach18-behavior-challenge`（[Discussion #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250)）的**阶段性公开研究笔记、Lean 4.36.0 形式化组件与精确障碍图谱**。
> - **18 态主挑战仍开放**：尚未找到同时满足 `pairRules + boundary + halt + boot` 全部条件的 18 态图灵机；本仓库**不申请**平台验收或积分。
> - **不构成一般 18 态无解性证明**：所有否定结果均严格标注其适用核/自由格/步数边界（区分精确 CDCL `UNSAT` / `T = ∞` 证明与限时搜索）。

---

## 核心成果一览 / Highlights

### 1. 四份独立严格编译通过的 Lean 4.36.0 证明文件（`lean/`）
均仅 `import Mathlib`，在 `goldbach-proofs` 锁定的 **Lean 4.36.0** + Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) 环境下以 `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true` 零警告通过，零 `sorry`、零 `native_decide`，41 条 `#print axioms` 全部严格落于标准公理 `[propext, Classical.choice, Quot.sound]`（详见 [`proof-audit.txt`](proof-audit.txt)）：

| 文件 | 核心已证定理 | SHA-256 |
| --- | --- | --- |
| [`lean/F12PairRules18.lean`](lean/F12PairRules18.lean) | **单一 18 态机全称 `100% pairRules` 定理**（`PASS #1` on 12-state clean core `f12_k1`：`pass_pairRules`、`pass_pairRules_official`、`pass_halt` 对全部 `p,q ≥ 2` 成立）+ `pass_boundary_obstruction` 精确障碍（`C(1,q)` 2q+30 步去 `pair(q+2,0)`） | `14A9AEB078D6B3857A25AE7C69A9A20AEED64268F40FC8160226A8E1F3343B5A` |
| [`lean/NonInner9Cores.lean`](lean/NonInner9Cores.lean) | **100% 非 `Inner9` 原创核心**：8 态单零安全蛙跳整除核 `LF8_DIV`（比 `Inner9` 少 1 态，`lf8_div_spec`/`lf8_div_guarded` 构造性仅用 `[propext, Quot.sound]`）+ 12 态零漂移双洞素性核 `K12_CYC` + 15 态 `K12_GB15 (f : Free9)`（内置 2 步 `B(1,q)` 与全称 `DP/LC/RC` 出口） | `CF2A86529F56AE18075C54AD3534736C573DC1B239A7E993315C0A7429802078` |
| [`lean/F13BoundaryAndIso.lean`](lean/F13BoundaryAndIso.lean) | PR `#10822` (`M_prim11_ZH`) 与 `Keep14Core` 左右镜像精确双模拟同构（`m_prim11_zh_step_bisim`/`run_bisim`）+ `Keep13` 边界死循环（`keep13_boundary_never_halts`）+ 唯一 3 格 8 步边界 `f13m1c1_b3e`（留 9 自由格 `Free9`） | `B1ACC19D410546023009438C1EA0FB0D7734EC292DA5DF02EFE2E0F87C7EBDE9` |
| [`lean/FastCoreSkeleton.lean`](lean/FastCoreSkeleton.lean) | 参数化 `FastCore (bi bj bk : Bool)` 覆盖全 8 种 `(i,j,k)` 极性（含 `FastCore0`/`CatalanMersenne16` 11 态核）与 `pairRules_of_flexible` 桥接框架 | `4D3A8DAEE998DFEDA9CBAE0B5BE5C373FBA4F7E498A2F4B6A8A75F0956BA8A5D` |

### 2. 五台独立复核通过的完整工作机（`machines/`）
- [`machines/G19J0_RECORD_S21.json`](machines/G19J0_RECORD_S21.json) & [`machines/M19J0_RECORD_S21.json`](machines/M19J0_RECORD_S21.json)：**21 态**完整通过 `B(1,q) + pairRules + halt`（基于去 `E` 13 态零漂移核 `G19_C13_J0FREE` / `M19_C13_J0FREE` + 7 态线性无移位环控制器）。
- [`machines/m19_c13_22_boot21.json`](machines/m19_c13_22_boot21.json)：**22 态自启动完整机**（`M19_C13` 13 态去 `E` 核 + **21 步空带自启动 `O@21`**）。
- [`machines/OPN22_0LB_BOOT.json`](machines/OPN22_0LB_BOOT.json)：**22 态 100% 非 `Inner9` 自启动完整机**（基于 `OddPerfect24` 循环空洞核 `OPN12` + 0 额外态统一归约 `O0=0LB` + **40 步空带自启动 `Z@40`**）。
- [`machines/K12_GB24.json`](machines/K12_GB24.json)：**24 态 100% 非 `Inner9` 完整机**（基于 `Kurepa18` 双洞核 `K12_GB15`）。

### 3. 完整研究与障碍报告（[`REPORT.md`](REPORT.md)）
汇总了横跨 `Inner9` 四大家族、6 大独立非 `Inner9` 算法体系（`OPN12`、`K12_CYC`、`LF8_DIV`、Controller-First 独立外环下界、1-Pass 联合除数、破坏复制/二进制/间距一元/埃氏筛/欧几里得 GCD）及 `Marker19` / 13 态去 `E` 核家族的精确 `UNSAT` / `T = ∞` 排除清单与结构根因诊断。

---

## 本地复现 / Reproduction

### 1. 独立 Python 标准库校验（零第三方依赖）
```bash
python verify_all.py
```
在精确冻结相对纸带语义下复核 `F12_PASS1`、`LF8_DIV`、`K12_CYC` 及全部 5 台完整工作机（`B(1,2..25)` + `586` 数对含奇合数 `25,35,49,77,91,121` + 空带启动）。

### 2. Lean 4.36.0 严格复编
在 [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) 的 `lean/` 目录下（保持锁定 Lean `4.36.0` 与 Mathlib 缓存，勿运行 `lake update`）执行：
```bash
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/F12PairRules18.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/NonInner9Cores.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/F13BoundaryAndIso.lean
lake env lean -j 1 -DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true --tstack=131072 /path/to/goldbach18-research-notes/lean/FastCoreSkeleton.lean
```

---

## 致谢与许可 / Attribution & License

采用 **Apache-2.0** 许可证（见 [`LICENSE`](LICENSE)）。感谢并署名以下 Apache-2.0 公开前置工作：
- Google DeepMind [`cryptids`](https://github.com/google-deepmind/cryptids)（`Goldbach19` by Teruhashisama & Gemini-neon；`Core12` / `CatalanMersenne16` / `Kurepa19` by Daniel Veljjanoski；`Kurepa18` by Alex Gu；`OddPerfect24` by Pascal Ochem / GPT-6.2-Astra / Daniel Veljjanoski）。
- [`CGandGameEngineLearner/goldbach-proofs`](https://github.com/CGandGameEngineLearner/goldbach-proofs) PR `#10349`（`Marscarponetomako`，`Marker19` 与 `Controllers.lean`）、PR `#10822`（`sdasdwcccs`，`M_prim11_ZH`）及 [Discussion #9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) 中分享搜索与语义复核的各位研究者。
