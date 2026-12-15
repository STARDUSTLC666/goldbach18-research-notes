# Goldbach 18-State Turing Machine Research & Obstruction Report

> **Scope & Disclaimer**
> This is an open research note accompanying `L-goldbach-tm-goldbach18-behavior-challenge` (`CGandGameEngineLearner/goldbach-proofs`, Discussion `#9250`).
> - **No complete 18-state solution has been found** (the challenge remains OPEN; this note does **not** claim challenge acceptance or desk points).
> - **This report does not claim a general impossibility proof** for arbitrary 18-state binary Turing machines. Exact exhaustive / CDCL `UNSAT` / `T = ∞` impossibility results are strictly separated from bounded-horizon SAT and heuristic search bounds.

---

## 1. Headline Formalized Results (Lean 4.36.0, Zero `sorry`, Standard Axioms Only)

All five standalone Lean files in `lean/` compile strictly against `CGandGameEngineLearner/goldbach-proofs`'s pinned Lean **4.36.0** (`leanprover/lean4:v4.36.0`, commit `611c117bfaf7b7ae1cfcf246ce6fba31e8f509e9`) and pinned Mathlib (`fc4f59e577feb1a4956671bc04ac18aaaf8cd842`) with `import Mathlib` only, `-DautoImplicit=false -DrelaxedAutoImplicit=false -DwarningAsError=true`, zero `sorry`, zero `native_decide`, and standard axioms only (`[propext, Classical.choice, Quot.sound]`). See `proof-audit.txt` for exact SHA-256 hashes and all 53 `#print axioms` logs.

### 1.1 Single 18-State Machine Satisfying Universal `pairRules` (`lean/F12PairRules18.lean`)
- On the 12-state (22-cell) clean-tape downward core `f12_k1` (eliminating state `C` via `(i=1, j=1)` polarity `O1=1RL, M1=1RB`), we constructed **6** 18-state machines (`PASS #1–#3` at `DP=8`, `PASS #4–#6` at `DP=9`) satisfying `pairRules` for **all** `p, q ≥ 2`.
- `PASS #1` (`C:--- 0LE | D:1LC 1RD | E:0LJ 1LE | J:0RP 1RO | O:1LD 1RL | P:0RO 1LQ | Q:0LR 1LQ | R:0RR 1RD` around `f12_k1`) is formally proved in `lean/F12PairRules18.lean`:
  - `Goldbach18F12.pass_pairRules` and `Goldbach18F12.pass_pairRules_official` (exact definitional match against the frozen `TmGoldbach18BehaviorChallenge` specification):
    - `∀ p q ≥ 2, p.Prime ∧ q.Prime → reaches M (pair entry p q) (pair entry (p + q) 2)`
    - `∀ p q ≥ 2, ¬(p.Prime ∧ q.Prime) → reaches M (pair entry p q) (pair entry (p - 1) (q + 1))`
  - `Goldbach18F12.pass_halt`: `∀ n, step M (output stop n) = none`.
  - `Goldbach18F12.pass_boundary_obstruction`: proves `∀ q, run M (pair entry 1 q) (2 * q + 30) = some (pair entry (q + 2) 0)` — documenting the exact missing condition (`C(1, q)` fails to halt at `output stop (q + 1)`, and blank-tape boot is not satisfied).

### 1.2 Brand-New 100% Non-`Inner9` Cores (`lean/NonInner9Cores.lean`)
Inspired by the two-hole shared-walk paradigm in `google-deepmind/cryptids`'s `Kurepa18` (Apache-2.0, Daniel Veljjanoski / Alex Gu), we constructed and formally proved three **100% non-`Inner9`** single-zero-safe cores:
1. **`LF8_DIV`** (8 states, 14 active cells — **1 full state smaller than `Inner9` and `DEST_DIV9`**, 2 full states smaller than `K10_DIV`/`T10`):
   - `TRa:0RTRb 1RTRa | TRb:1RBE 1RTRb | BE:NDIV 0LTLa | TLa:0LTLb 1LTLa | TLb:1RF 1LTLb | F:0RF3 0RTRa | F3:0RBE_D 1RF3 | BE_D:DIV 0LTLa`
   - Proved constructively in Lean 4.36.0 (`lf8_div_spec`, `lf8_div_guarded` — axioms `[propext, Quot.sound]` only, no `Classical.choice`!) for all `d ≥ 2, p ≥ 2` and arbitrary outer tapes `l, r`: exits `BE_D:0` iff `d ∣ p`, and `BE:0` exposing exact remainder `p % d` iff `¬(d ∣ p)`.
   - Exact CDCL compression proves `LF8_DIV → 7` is **`28/28` (100%) `UNSAT`** (sharp 8-state optimum).
2. **`K12_CYC`** (12 states, 22 fixed cells, zero tape drift, single-zero-safe, separate `PRIME`/`COMP` exits):
   - Proved universally (`k12_cyc_prime`, `k12_cyc_comp`, `k12_cyc_spec`) for all `p ≥ 2` and arbitrary outer tapes `l, r`.
3. **`K12_GB15 (f : Free9) : Machine 18`** (15 states, 27 fixed cells, leaving 9 free non-halt cells `O0, M0, X0, Q0, Q1, R0, R1, S0, S1` completely arbitrary):
   - Proved universally (`k12_gb15_boundary`, `k12_gb15_halt`, `k12_gb15_dp_exit`, `k12_gb15_lc_exit`, `k12_gb15_rc_exit`, `k12_gb15_pairRules_of_ports`, `k12_gb15_official_compat`): exact 2-step `B(1, q) → output C (q + 1)` and shift-free aligned exits for all `p, q ≥ 2`.

### 1.3 PR `#10822` Isomorphism, `Keep13` Obstruction & Unique 3-Cell Boundary `f13m1c1_b3e` (`lean/F13BoundaryAndIso.lean`)
- **`M_prim11_ZH ≅ Keep14Core`**: proves exact step-by-step and multi-step bisimulation (`m_prim11_zh_step_bisim`, `m_prim11_zh_run_bisim`) under L↔R tape reflection and an explicit bijection `Fin 12 ≃ Fin 12` between `M_prim11_ZH` (public Apache-2.0 PR `#10822`) and `Keep14` minus `{O, C, P}`.
- **`Keep13` Boundary Obstruction**: proves (`keep13_boundary_never_halts`) that omitting guard state `C` traps `pair O 1 q` in a period-2 cycle `M@1 ↔ B@2` for every `q`, regardless of `O0, P0, P1`.
- **`f13m1c1_b3e`**: proves universally over arbitrary `bk : Bool` and arbitrary `f : Free9` (9 free non-halt cells) that the 3-cell boundary `C0=1RD, D1=1LE, E1=0LB, D0=---` reaches `output sD (q + 1)` in 8 steps and preserves universal `DP/LC/RC` exits (`f13m1c1_b3e_boundary_run`, `f13m1c1_b3e_pairRules_of_ports`).

### 1.4 Unified 8-Variant `FastCore` / `FastCore0` Proof Skeleton (`lean/FastCoreSkeleton.lean`)
- Parameterized `FastCore (bi bj bk : Bool)` covering all 8 `(i, j, k)` polarities of the 13-state (24-cell) downward dirty-tape core (`FastCore` `k=1` and `FastCore0`/`CatalanMersenne16` `k=0`), with `dpTape`/`lcTape`/`rcTape` exits and `pairRules_of_flexible` bridge to the official specification.

### 1.5 Record 16-Transition Lossless Primality Core `DIV8_16T` (`lean/Div8Core16T.lean`)
- Exhaustive sister-core enumeration around `xiyveyveyve`'s 17-transition `DIV8_#9` core (Discussion `#9250`) uncovered **`DIV8_16T`**, reducing the active transition count to **16** across 9 rows (`7(0)` and `8(0)` both unused -> leaving **19 free non-halt cells** inside an 18-state machine):
  - `0:1L0 0L1 | 1:1L2 1L1 | 2:1R7 0R3 | 3:1R5 1R3 | 4:0L0 1R0 | 5:1L4 0R5 | 6:0R8 1R6 | 7:--- 0R6 | 8:--- 0L1`
- Formally proved in `lean/Div8Core16T.lean` (`EXIT:0`, `60.7s`, 12 audited theorems) for **all `n ≥ 2`**, **all arbitrary outer half-tapes `l, r : Bits`**, and **all arbitrary fill transitions `f70, f80`**:
  - `div8_16t_transition_count` / `div8_16t_free_cells`: exact 16 active transitions (`7(0) = 8(0) = none`).
  - `div8_16t_spec` / `div8_16t_never_visits_70_and_first_exit`: `7(0)` is never visited, `8(0)` is reached for the first time with exact smallest divisor `d = n.minFac` and quotient `k = n / d`, leaving `l 1^{n-k} 0 1^{d-1} 0 [8:0] 1^{k-1} r` with exact two-sided wall safety (`minL = -2`, `maxR = n + d - 2`).
  - `div8_16t_peekR1_iff_prime`: 1-step right peek `(div8_exitConfig n).2 1 = false ↔ Nat.Prime n`.

---

## 2. Verified Complete Working Machines (`machines/`, Checked by `verify_all.py`)

All nine JSON machines in `machines/` are independently verified by `verify_all.py` on exact frozen semantics across `B(1, 2..25)`, all `576` pairs `2 ≤ p, q ≤ 25`, and extended odd composites/semiprimes `(25,2), (2,25), (35,2), (2,35), (49,2), (2,49), (25,35), (49,25), (77,2), (91,2), (121,2), (2,121)` (`586` pairs + `24` boundaries per machine):

| File | States | Core Architecture | Blank-Tape Boot | Key Properties |
| --- | ---: | --- | --- | --- |
| `machines/G19J0_RECORD_S21.json` | **21** | `G19_C13_J0FREE` (13-st E-eliminated `Goldbach19` core) | None | 7-state shift-free linear controller; exact 2-step `B(1,q)` |
| `machines/M19J0_RECORD_S21.json` | **21** | `M19_C13_J0FREE` (13-st E-eliminated `Marker19` core) | None | Same 7-state linear controller; 7 non-destructive `1`-scanners |
| `machines/X4_LIN_K14_S21.json` | **21** | `keep14` (`DIV9 mir=1 spl=7(1)`) | None | **100%-linear** (zero `O(p²)` shift loop!); exact 2-step `B(1,q)` |
| `machines/X4_LIN_FC15_S22.json` | **22** | `M19_FC15_CLEAN` (`M19_INNER9 mir=1`) | None | **100%-linear** (zero `O(p²)` shift loop!); all 7 ND scanners intact |
| `machines/m19_c13_22_boot21.json` | **22** | `M19_C13` (13-st E-eliminated `Marker19` core) | **Self-booting (`O@21`, `D@22`, `Q@22`)** | Exact 2-step `B(1,q)`, zero block drift |
| `machines/OPN22_0LB_BOOT.json` | **22** | `OPN12` (**100% non-`Inner9`** cyclic-hole core from `OddPerfect24`) | **Self-booting (`Z@40`)** | 0-extra-state `O0=0LB` unified `DP/LC/RC` reduction; verified 2M steps to `N=78` |
| `machines/K12_GB24.json` | **24** | `K12_GB15` (**100% non-`Inner9`** two-hole core from `Kurepa18`) | None | Exact 2-step `B(1,q)`, shift-free linear controller |
| `machines/DIV8_16T_S54_BOOT14.json` | **54** | `DIV8_16T` (16-trans lossless `O(n)`-drift core) | **Self-booting (`c7@14`)** | 89 outer cells (only 2 unused half-cells); `(121, 2)` in **47,412 steps** |
| `machines/DIV8_16T_S57_OC85_BOOT14.json` | **57** | `DIV8_16T` (16-trans lossless `O(n)`-drift core) | **Self-booting (`c7@14`)** | **85 outer cells** via double `c6` `SHIFT_LEFT_BY_2` core borrowing + unified right-pop swap |

---

## 3. Summary of Exact Obstructions & Search Bounds (So Others Need Not Repeat Them)

All exact `UNSAT` bounds below were produced with cold-start `CaDiCaL 1.9.5` (`--bwd-head`, exact head parity, lightcone aliasing, `Flexible` reachability, and automatic `T = ∞` dead/collision port pruning) and custom `u128` Rust lazy-DFS engines with Brent cycle detection.

### 3.1 `Inner9` Four Core Families (100% 5-Open Exact `UNSAT` Closure)
- **`ref19` 19→18 controller merges**: `36/36` (`T=(38,28,38)`) + `6/6` deep (`T=(48,38,48)`) **100% exact `UNSAT`**.
- **`Keep14` (`M_prim11_ZH` mirror) & `ref18`**: `keep14_bridge` `16/16` + `merge16` `10/10` + `Keep14` `48/48` + `ref18` `56/56` 5-open windows **100% exact `UNSAT`**.
- **`FastCore` / `FastCore0`**: `367/448` (`81.9%`) WLOG `O0` and `296/416` (`71.2%`) non-fresh `X1` proved **`T = ∞` impossible**; `24/24` 5-open windows (`bridge18`, `l1e_e1ld`, `fc0_bridge`) + both 6-open `bridge18` port relaxations (`K0`, `X0`) **100% exact `UNSAT`**.
- **`Core12` (`f12_k1/k0`, `fc12_k1/k0`)**: `202/224` (`90.2%`) WLOG `O0` and `3,571/3,623` (`98.6%`) of all `k_B ≤ 6` boundaries proved **`T = ∞` impossible**; `24/24` 5-open `PASS #1/#4` repair windows + `15/23` complete `k_B ≤ 6` boundary gadgets + `10/10` `PASS #1/#4` alternative-`stop` (`stop ∈ {D,E,J,Q,R}`) + both `M0`-unlocked early-core windows **100% exact `UNSAT`**.
- **`f13m1c1_b3e`**: `99.63–99.66%` of `313,344` WLOG 3-cell prefixes proved **`T = ∞` impossible**; `45/45` 4–5 open windows + entire 6-open subtree `(O0=0LE, E0=0LC, P1=1LJ)` **100% exact `UNSAT`**; `2,219/2,219` (`100%`) surviving 6-open cubes across `11_k1` & `11_k0` swept (`0` hits).

### 3.2 Six Independent Non-`Inner9` Paradigms — Cross-Architecture 12-State Core & 6-State Controller Lower Bounds
1. **Universal 12-state primality core barrier across 4 independent core mechanisms**:
   - `OPN12 → 11` (cyclic-hole): `66/66` 1z-safe + `66/66` 2z-safe + `28/32` `3→2` exact `UNSAT` + `65/65` (`2ex`) / `65/66` (`1ex`) drift+dirty-tape exhausted (`0` hits).
   - `K12_CYC → 11` (two-hole): `66/66` 1z-safe + `66/66` 2z-safe + `4/4` single-exit `K11_1EX` + `40/48` `3→2` exact `UNSAT` + `66/66` drift+dirty-tape exhausted (`0` hits). Across all 8 orientations and `0↔1` duals (`122/122` exhausted), **no `≤ 14`-state Goldbach wrapper exists** and `K12_GB15` is unique (`K12_GB15 → 14`: `38/38` exact `UNSAT`).
   - `LF8_DIV` (8-state leapfrog, `28/28` `→ 7` `UNSAT`): all `≤ 11`-state primality wrappers (cyclic 1z & external 2z) exact `UNSAT`; block-swap unswapping costs `+6..+7` states (`LF14_SICYC` drifting / `LF21_ZD` zero-drift).
   - `K10_DIV → 9` (`45/45`) and `T10 → 9` (`45/45`) exact `UNSAT`.
2. **Standalone 2-pass outer controller lower bound (Controller-First SAT)**:
   - Across all 5 oracle-core contracts (`G19`, `G19@q`, clean-tape, `00`-gap, single-exit), pure `DP+LC+RC` is exact `UNSAT` at `N ≤ 4`, and with `B(1, q) → H(q+1)` is exact `UNSAT` at **`N ≤ 5`** (requiring `≥ 6` states unless the core donates scan/shift transitions to the outer controller — `Goldbach19`'s 5-state outer controller actually executes `12` active transitions = `7` outer + **`5` core-donated cells**).
3. **Alternative-paradigm verified lower bounds**:
   - Unified 1-pass joint-`(p, q)` external-`1^d` divisor: `≥ 23–25` states (explicit verified prototype tested on `1..25 × 2..25` + 58-step boot).
   - Destructive copy-and-divide (`DEST_DIV9` 9st + `UNARY_COPY5` 5st): `≥ 22–24` states.
   - Unary-to-binary (`U2B_11` alone = 11st): `≥ 30` states; spaced-unary (`10`-grid wrapper alone ≥ 13st): `≥ 25` states.
   - Unary Euclidean-GCD (verified explicit `EUCLID_GCD` 625/625 pass): `≥ 28–30` states; 2-symbol Sieve of Eratosthenes (no tape persistence allowed by frozen `pairRules` + 2-bit delimiter overhead): `≥ 26–33` states.

### 3.3 `Marker19` (`PR #10349`) & 13-State E-Eliminated Cores (`M19_C13`, `G19_C13`, `J0FREE`, `CLEAN14O`)
- **`Marker19` `19 → 18` compression**: `10/10` outer controller `2→1`, `13/13` exact `1`-locked scanners `2→1`, `3/3` (`48/48` L2) `{BFN, BLF, BLN}` `3→2` triples **100% exact `UNSAT`**; Rust DFS exhausted `132/170` full-rewire `2→1` (`131/131` all `op ≤ 5`), `5,797/5,797` `2→1 + 1-mut`, and `482/969` routed `3→2` (`0` hits).
- **1D `Core14 → 13` compression**: `91/91` (`100%`) on `Marker19` AND `91/91` (`100%`) on `Goldbach19` proved exact `UNSAT` under BOTH strict `Outer5` AND `E0/J0`-free relaxed `REL_SH`; `20/20` (`100%`) `J0`-preserved clean-`PRIME` `3→2` triples exact `UNSAT`.
- **Bit-conservation dilemma of deleting `E`**:
  - Preserving `C1=1RD` (`0 0 1^p 0` on `PRIME`) yields **exactly 2** `M19_CLEAN14O` and **2** `G19_CLEAN14O` cores, which lock `O0` and `J0` (all `8/8` 18-state completions exact `UNSAT`).
  - Flipping `C1=0RD` frees `J0` and `O0` (yielding unique `M19_C13_J0FREE` and `G19_C13_J0FREE`), but erases the `p`-th `1` on every prime (`1^{p-1} 00`), forcing `DP ≥ 6–7` cells and `COMP ≥ 7–8` cells inside 9 free cells (`1,152/1,152` linear `P1=1RP` on `M19_C13`, all 4 `J0FREE` cores with `J0=1LQ, Q1=0LK`, and `5/5` (`29/29` L1/L2) `M19_C13_J0FREE` 18-state `COMP` families all closed with `0` hits; best complete machines reach **21** states / **22** self-booting).

### 3.4 Campaign X — Absorbing Community Discoveries (`DIV8`, `DIV7`, `STOP`-Splicing, `NEW19`, and Backward Predecessor Closure)
Following `xiyveyveyve`'s Discussion `#9250` post (`DIV8`, `DIV7`, `STOP`-splicing `W ≤ 7`, `NEW19`) and `lishuchen0625-cyber`'s exact finite backward predecessor closure from `C(1, 5)`, we ran a 5-track Campaign X producing **287+ additional exact CDCL `UNSAT` proofs**, a Lean 4.36.0 formalization of `DIV8_16T`, and billions of backward-pruned Rust DFS nodes (`0` full 18-state hits):

1. **`DIV8_16T` (16-Transition Core) & Exact Subproblem Lower Bounds (`79` exact `CaDiCaL195` `UNSAT` proofs + `2` sharp SAT witnesses)**:
   - Exhausting `≤ 17`-transition sisters around `DIV8`'s 11-cell engine yielded `17` unique verified cores (`n=2..224`), headed by **`DIV8_16T`** (16 transitions, `7(0)` & `8(0)` unused -> **19 free non-halt cells**, formally proved in `lean/Div8Core16T.lean`) and an embedded 0-cost `SHIFT_LEFT_BY_2` engine (`c6→c8→c1→c2→c7→c6`) discovered by `CaDiCaL195`.
   - Even allowing **full core reuse** of `DIV8_16T`, exact `CaDiCaL195` proofs (`0` open cubes, non-erasing sink-goal) establish:
     - `PREP_Q + B(1, q)`: `k ≤ 3` `6/6` `UNSAT` -> **`≥ 4` extra states (`≥ 8` outer cells)** (**exact sharp optimum**: `k = 4` witnesses synthesized via `c6` `SHIFT_LEFT_BY_2`, `210/210` pass);
     - `DP_FINISH`: `w = 1, 2` `UNSAT` -> **`≥ 3` working states (`≥ 7` outer cells)**;
     - `RC_PULL` (`1^{q-k} 0 1^{d-1} 0 [8:0] 1^{k-1} → 1^{q-1}`): `w = 1, 2` `UNSAT` -> **`≥ 3` working states (`≥ 7` outer cells)**;
     - `BLOCK_SWAP + DIV8_16T`: **`49/49` cubes (`100%`) `UNSAT`** -> **`≥ 3` working states (`≥ 7` outer cells)** (standalone `BLOCK_SWAP`: `≥ 4` states / `≥ 8` cells).
   - This rigorously confirms `xiyveyveyve`'s `≥ 30–40` outer-cell estimate: the 4 disjoint forced primitives sum to `≥ 29` outer cells plus 2-pass dispatch/return, well above 19 free cells. Explicit compressed verified self-booting `DIV8_16T` machines reach **54 states / 89 outer cells** (`DIV8_16T_S54_BOOT14.json`) and **57 states / 85 outer cells** (`DIV8_16T_S57_OC85_BOOT14.json`), both booting in **14 steps** from `c7` and running `(121, 2)` in `< 48.2k` steps.

2. **Closing the `8–11`-State Primality Core Gap (`118` exact CDCL `UNSAT` proofs)**:
   - **`9–11`-state `O(1)`-drift gap (`42` exact `UNSAT`)**: `MIR_DIV8_16T` 11-cell engine under 1z-safe `O(1)`-drift `5/5` `UNSAT` (`N=9,10,11` `1ex` & `N=10,11` `2ex`), `00`-safe/unlocked `N=9,10` `UNSAT`; `DIV7` `O(1)`-drift `6/6` `UNSAT` (`N=9,10`); `LF8_DIV` `O(1)`-drift `6/6` `UNSAT` (`N=9,10` & `N=11` `2ex`); `M19/G19_INNER9` zero-drift `8/8` `UNSAT` (`N=10,11`); forcing any 4th ND `1`-scanner onto `MIR_DIV8_16T` (`O(n)` drift allowed) `4/4` `UNSAT`. Root cause: `DIV8` achieves 16–17 transitions only by laying out two disjoint `O(n)` blocks (`1^d 0 1^{n-1}`, width `2n - 1`), which cannot fold into `O(1)` drift.
   - **True `8`-state (`≤ 15`-transition, no 9th row!) `O(n)`-drift (`52` exact `UNSAT`)**: `DIV8_16T` `in11` `5/5` + single-state unlocks `5` + `22/36` `9→8` state merges `UNSAT`; `DIV7`/`MIR_DIV7` + 1 state `12/12` `UNSAT`; `LF8_DIV`/`MIR_LF8_DIV` `8/8` `UNSAT`.
   - **`9–10`-state one-sided `O(n)`-drift CLEAN-EXIT (`minL ≥ -2`, clean single block `1^{m+δ}` on both prime and composite) (`24` exact `UNSAT`)**: `M19_INNER9 → N=10` `4/4`, `LF8_DIV → N=9` `6/6` & `N=10` `6`, `DIV7 → N=9` `4/4` & `N=10` `2/2`, `DIV8_16T in11 → N=9 2ex` `2/2` all exact `UNSAT`.

3. **`M19_INNER9` `W ≤ 7` + `STOP`-Splice Census & Backward-Closure Rust/SAT Attack (`90` exact `UNSAT` + `> 10B` Rust nodes)**:
   - Complete `W ≤ 7` + `STOP`-splice enumeration on `Marker19`'s non-destructive `M19_INNER9` (`mir=0, 1`) yields **`0/68`** at `W ≤ 5` (100% exhausted), **`2` unspliced `mir=1` `W = 6` skeletons** leaving **11 free cells with all 7 ND `1`-scanners intact** (`M19_M1_W6_CLEAN` / `M19_M1_W6_ALT`), and `55` `W = 7` skeletons (`3` `mir=0`, `49` `mir=1`, `3` `STOP`-spliced) — with **`0/57` separating `PC/QC` exits** (confirming `DIV9`'s `0/1,455` wall extends to `M19_INNER9`).
   - Exact Rust (`m19_blast18`, `allow_all=1` + `lishuchen` `C(1, 5)` backward predecessor closure, pruning **99.17%** = `61.47M / 61.99M` shift-loop leaves as `T = ∞`) and `CaDiCaL195` prove on both `M19_M1_W6` (`11` free cells) and `DIV9_M1_W5 spl=7(1)` (`12` free cells): linear `DP ≥ 7` (7 gadgets on `M19_M1_W6`, 1 each on `DIV9_M1_W5 L3/L5`, `0` full extensions) and linear `COMP ≥ 8` (`DP + COMP ≥ 15 > 11–12` free cells, requiring `≥ 3–4` shared cells), plus `DP, COMP ≥ 7` (`m=1`) on `M19_M1_W6` and `S=14` `DP/LC/RC` `UNSAT` across both families.
   - `NEW19`-style core re-entry on `Marker19`/`Goldbach19` (`72` exact `UNSAT` proofs across surgical `3–5`-open windows, deep `T=96` `R0 → core`, `PASS #1/#4 + S`, `l1e/bridge18 + S`, and `21→20` linear compression) plus discovery of **6 new `100%`-linear (zero `O(p²)` shift loop) complete Goldbach TMs**: **21-state `X4_LIN_K14_S21.json`** (`keep14`) and **22-state `X4_LIN_FC15_S22.json`** (`M19_FC15_CLEAN`).

---

## 4. Attribution & License

Licensed under the **Apache License, Version 2.0** (see `LICENSE`).
This research builds upon and credits the following Apache-2.0 public works:
- `google-deepmind/cryptids` (`Goldbach19` by Teruhashisama with Gemini-neon; `Core12` / `CatalanMersenne16` / `Kurepa19` by Daniel Veljjanoski; `Kurepa18` by Alex Gu; `OddPerfect24` by Pascal Ochem / GPT-6.2-Astra / Daniel Veljjanoski).
- `CGandGameEngineLearner/goldbach-proofs` PR `#10349` (`Marker19` and `Controllers.lean` by `Marscarponetomako`, commit `9ddc78d8aa5c1731544c98ea38adc471d1617391`) and PR `#10822` (`M_prim11_ZH` by `sdasdwcccs`).
- Community discoveries and semantic audits in `CGandGameEngineLearner/goldbach-proofs` Discussion `#9250`, including `xiyveyveyve` (`DIV8`, `DIV7`, `STOP`-splicing `W ≤ 7`, `NEW19`, and orthogonal `PASS #1`/`LF8_DIV`/`OPN12`/`K12_CYC` sweeps) and `lishuchen0625-cyber` (exact finite backward predecessor closure from `C(1, 5)`).
