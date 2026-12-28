/-
Copyright (c) 2026 STARDUSTLC666. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: STARDUSTLC666
-/
import GoldbachCircleToolkit.UnarySampleKit

namespace GoldbachCircleToolkit.UnarySample

/-- A gap of 60 defeats every period through 6. Period 7 separates the two
samples. This checks both implications without enumerating transition tables. -/
theorem budgetDemo :
    ¬ Realizable 6 {59} {119} ∧ Realizable 7 {59} {119} := by
  simp only [realizable_iff]
  decide

/-- Two pairs can interact. Each pair alone is feasible with three states. -/
theorem jointDemo :
    Realizable 3 {4} {6} ∧ Realizable 3 {4} {7} ∧ ¬ Realizable 3 {4} {6, 7} := by
  simp only [realizable_iff]
  decide

/-- Requiring acceptance at time zero rules out the last surviving period. -/
theorem initialLabelDemo : ¬ Realizable 7 {0, 59} {119} := by
  rw [realizable_iff]
  decide

end GoldbachCircleToolkit.UnarySample
