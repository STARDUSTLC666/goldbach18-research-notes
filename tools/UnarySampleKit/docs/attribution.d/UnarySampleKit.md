# UnarySampleKit

- Contributor: [STARDUSTLC666](https://github.com/STARDUSTLC666), Apache-2.0. Developed with GPT-6 in Codex.
- [Library](../../lean/GoldbachCircleToolkit/UnarySampleKit.lean) and [worked examples](../../lean/Examples/UnarySampleKitDemo.lean). The only library import is Mathlib.
- This is a new implementation of the classical finite-orbit tail and cycle argument. The application that motivated it was the contributor's seven-control experiment in [the TM18 research notes](https://github.com/STARDUSTLC666/goldbach18-research-notes), related to [discussion 9250](https://github.com/CGandGameEngineLearner/goldbach-proofs/discussions/9250). No third-party code or machine transitions are included.

## Scope

In `GoldbachCircleToolkit.UnarySample`, `Realizable k yes no` asks for a start state, a deterministic self-map of `Fin k` and a Boolean label on each state. Time zero observes the start. The two finite sets are arbitrary and may overlap.

For each period `p` from 1 to `k`, the longest possible prefix has length `k - p`. Beyond it, indices congruent modulo `p` must agree. Equal indices always agree. The function `periods` discards exactly those periods with a conflicting pair. The theorem `realizable_iff` proves both directions. Use `advance` and `output` for a realization from any surviving period.

For example, times 59 and 119 with opposite labels rule out periods 1 through 6. Period 7 works unless time zero must also be positive. The demos check both outcomes and a second example where each constraint is feasible in isolation.

The filter tests at most `k * yes.card * no.card` pairs, counting one test for each period and pair. It does not iterate up to the largest sample index. The realization function `position` does use iteration. `small_obstruction` proves existence of a subcertificate with at most `k` examples of each sign. It makes no minimality claim.
