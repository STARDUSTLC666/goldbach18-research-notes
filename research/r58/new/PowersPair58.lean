import PowersPrime58
import TrackExact57
import BootProfile57
/-! The optimal two tests for queries to independently chosen maps
on 18 states. All start states may be observed. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Goldbach18.Powers58
open Finset Function Tracks57 GoldbachCircleToolkit.UnarySample

lemma composite {q : ℕ} (d : ℕ) (l : 1 < d) (u : d < q) (e : d ∣ q) :
    ¬q.Prime := by
  intro h
  rcases (Nat.dvd_prime h).mp e with a|a <;> omega

lemma early (i : ℕ) (lo : 20 ≤ i) (hi : i < 37) : i.Prime ↔ (i + 12252240).Prime := by
  interval_cases i
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 3 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_true (by decide +kernel) large23
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 5 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 3 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_true (by decide +kernel) large29
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_true (by decide +kernel) large31
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 3 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 5 (by decide) (by decide) (by decide))
  · exact iff_of_false (by decide +kernel) (composite 2 (by decide) (by decide) (by decide))

def same (k i j : ℕ) : Prop := ∀ f : Fin k → Fin k, f^[i-3] = f^[j-3]

theorem bridge {k : ℕ} (h : k ≤ 18) : same k 37 12252277 := by
  apply all_functions.mpr
  intro d hd
  have u := mem_Icc.mp hd
  have t : ∀ d ∈ Icc 1 18, (37-3 : ℕ) % d = (12252277-3 : ℕ) % d := by decide +kernel
  exact Or.inr ⟨by omega, by omega, t d (mem_Icc.mpr ⟨u.1, u.2.trans h⟩)⟩

theorem only {i j : ℕ} (a : 4 ≤ i) (lt : i < j) (hi : j ≤ 12252277) :
    (same 18 i j ∧ ¬(i.Prime ↔ j.Prime)) ↔ (i = 37 ∧ j = 12252277) := by
  constructor
  · rintro ⟨h,bad⟩
    have forced (d : ℕ) (hd : d ∈ Icc 1 18) : 18 - d ≤ i-3 ∧ d ∣ j-i := by
      rcases all_functions.mp h d hd with z|⟨l,_,e⟩
      · omega
      refine ⟨l, ?_⟩
      rw [show j-i=(j-3)-(i-3) by omega]
      exact (Nat.modEq_iff_dvd' (by omega)).mp e
    have lo := (forced 1 (by decide)).1
    have step : 12252240 ∣ j-i :=
      Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd (Nat.lcm_dvd
        (Nat.lcm_dvd (forced 16 (by decide)).2 (forced 9 (by decide)).2)
        (forced 5 (by decide)).2) (forced 7 (by decide)).2)
        (forced 11 (by decide)).2) (forced 13 (by decide)).2) (forced 17 (by decide)).2
    have eq : j = i + 12252240 := by omega
    by_cases x : i < 37
    · rw [eq] at bad
      exact (bad (early i (by omega) x)).elim
    omega
  rintro ⟨rfl,rfl⟩
  exact ⟨bridge le_rfl,fun x => not37 (x.mp (by decide +kernel))⟩

open Port56 in
theorem two {k : ℕ} {f : Plug} (hk : k ≤ 18) (p : Progress f)
    (h : ∀ i j, 4 ≤ i → 4 ≤ j → same k i j → (grows f 2 i ↔ grows f 2 j)) :
    ¬(RightAtTwo f 37 ∧ RightAtTwo f 12252277) := by
  rintro ⟨u,v⟩
  exact p.exclusive (by decide : 2 ≤ 12252277)
    ⟨(h _ _ (by decide) (by decide) (bridge hk)).mp (u.1 (by decide +kernel)),v.2 not37⟩

end Goldbach18.Powers58
#print axioms Goldbach18.Powers58.bridge
#print axioms Goldbach18.Powers58.only
#print axioms Goldbach18.Powers58.two
