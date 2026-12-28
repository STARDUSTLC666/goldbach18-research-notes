# R56 • Single-tape machines for discussion 9250

The unrestricted [18-state challenge](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250) remains open here. The separate no-repeat problem for the designated R-start machine also remains open.

## Eight inputs determine the blank-run outcome up to three alternatives

Keep eleven rows of [this controller](new/Port56.lean). It starts in F, uses O as the pair state and halts on R reading 0. In the seven rows G, H, I, K, L, M, N allow a 1 to be preserved with a move right to any of these seven states. On 0 allow 0RO, 0LC or 0LP. The label of each state matters.

There are $21^7=1,801,088,541$ such transition tables. Use the positive-time reachability specification for pairs with first argument two, testing each second argument from two through nine. Exactly 17,280 pass. They split into three equal classes of 5,760, with exact blank-run behavior given below.

| First return of the reader | Accepted set, for $q\ge2$ | Blank run |
|---|---|---|
| position 7 to 2 | 2, 3 and $q\ge4$ with $q\bmod5\in\{0,2\}$ | halts at H(16) after 1,160 steps |
| position 7 to 4 | 2, 3, 5 and $q\ge6$ with $q\bmod3=1$ | never repeats a configuration |
| position 7 to 6 | 2, 3, 5, 7 | halts at H(16) after 1,520 steps |

Here positions count the number of ones consumed starting in G. All of the tables fail on (2,11). Passing (2,13) is equivalent to non-repetition from blank, conditional on the initial eight answers within this family. See [the classification](new/Trio56.lean), [the probe](new/Probe56.lean), [the labeled count](new/Roster56.lean) and [the three exact counts](new/Split56.lean). The [interactive simulator](三种结局.html) covers every surviving table. [Variants56](new/Variants56.lean) gives three representatives differing in just the target of N1.

More generally, [Reader](new/Reader56.lean) permits arbitrary subcomputations as long as each one-symbol advance restores the tape and implements a fixed finite-control transition. For at most seven controls, the unique two-input suite with the smallest possible maximum second argument is (2,61) and (2,121). For test budgets 2, 3, 4, 5 and at least 6 the optimal maxima are 121, 35, 25, 13 and 11. See [KitExact56](new/KitExact56.lean) and [KitOptimal56](new/KitOptimal56.lean). The seven free rows need not be a reader in the original challenge. [Joint56](new/Joint56.lean) permits joint manipulation of both blocks.

## A lower bound independent of the controller

Assume any k-state table satisfies all pair rules, unit outputs and terminal behavior. No blank launch is required. Let $n$ be the number of steps on any path from $C(p,q)$ to $C(r,s)$ with $p,q\ge2$, $r\ge1$, $s\ge2$ and $p+q<r+s$. Write $D=p+q+3$. For every natural number m,

$$Dm\le n+4\sum_{j<m}(m-j)k^j.$$

Thus $D\lfloor\log_kD\rfloor\le n+4D$. For $k=18$, setting $L=\lfloor\log_{18}D\rfloor$ yields $4DL+L+1\le4n+D$. In particular the prime-pair merge already costs $\Omega(D\log D)$ in either order, even if the second input stays fixed at two. The case 524,287 and 2 costs at least 2,150,704 steps. See [the local version](new/LocalBound56.lean), [the rate](new/RiseLog56.lean), [merges](new/RiseMerge56.lean) and [the concrete example](new/Challenge56.lean).

The key obstruction for the first block is temporal. A repeated crossing sequence in the same terminal zone yields a family of spliced paths. Inserting x cells costs at most $(2n+x+1)n$ steps in total. A shifted factorial forces n consecutive ordinary decrements with each costing at least $2n+x+1$. [The bridge lemma](new/FlowBridge56.lean) forces those decrements to be paid before the target, even with the positive-time semantics. Possible detours are handled using [uniqueness of visit times](new/FlowPair56.lean). For a stationary target a return to the source contradicts that same uniqueness. See [RiseForce56](new/RiseForce56.lean) and [RiseBoth56](new/RiseBoth56.lean).

The earlier [crossing-sequence bound by Sesame7](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250#discussioncomment-20678728) addresses prescribed successors at first argument two. This extension covers all rising paths and both input blocks. A separate [ordinary update theorem](new/SeedSharp56.lean) gives $q\lfloor\log_k\operatorname{minFac}(q)\rfloor\le 2n$ whenever p is prime and q is composite, with no time charged to a later unit computation.

## Original machine and verification

For the designated R-start machine, [triggered](new/FlowReverse56.lean) gives a necessary pattern of many disjoint earlier segments matching later ones in state and read bit. [The time estimate](flow.md) applies conditionally on a sufficiently long successful prefix. Matching observations at two places does not imply equality of the entire tape.

All 97 new Lean 4.36.0 modules passed strict compilation and independent module replay with prior dependency caches. See [the build notes](README.md), [axiom reports](logs/compile.log) and [kernel replay](logs/kernel.log). The finite runs in the simulator and the twenty-state control experiment serve as additional checks.
