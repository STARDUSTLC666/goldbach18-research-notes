import DropMenu60
/-! Every block of ten consecutive bases contains one whose powers
of all exponents at least two require dense erasure on every descent. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
set_option maxRecDepth 16000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset Powers58
variable {k c d x m : ℕ} {M : Machine k} {o z : Fin k}

def Power (M : Machine k) (o : Fin k) (c x : ℕ) : Prop :=
  ∀ n : ℕ, 2 ≤ n → reaches M (pair o 2 (x^n)) (pair o 1 (x^n+1)) ∧ Mark M o (x^n) c

theorem Guard.power (g : Guard M o c d) (v : Valid M o z) (hx : 2 ≤ x)
    (cop : Nat.Coprime x d) : Power M o c x := by
  intro n hn
  have lower : 2 ≤ x^n := hx.trans (Nat.le_self_pow (by omega) _)
  refine ⟨(v.updates _ _ le_rfl lower).2 ?_,g _ lower (cop.pow_left _)⟩
  intro both
  have alt := (Nat.dvd_prime both.2).mp (dvd_pow_self x (show n ≠ 0 by omega))
  have gt : x^1 < x^n := Nat.pow_lt_pow_right (by omega) (by omega)
  rw [pow_one] at gt
  omega

theorem interval (v : Valid M o z) (g : Guard M o c d) (hx : 2 ≤ x)
    (pos : 0 < d) (test : ∀ r ∈ List.range d, ∃ i ∈ List.range m, (r+i).Coprime d) :
    ∃ i < m, Power M o c (x+i) := by
  obtain ⟨i,hi,h⟩ := test _ (List.mem_range.mpr (Nat.mod_lt x pos))
  refine ⟨i,List.mem_range.mp hi,g.power v (by omega) ?_⟩
  rwa [Nat.coprime_iff_gcd_eq_one,← ((Nat.mod_modEq x d).add_right i).gcd_eq]

theorem tenBases {N : Machine 18} {i z : Fin 18} (v : Valid N i z) (hx : 2 ≤ x) :
    ∃ j < 10, Power N i 17 (x+j) := by
  obtain ⟨d,h,g⟩ := guard18 v
  have cert : ∀ t ∈ six, 0 < t ∧ ∀ r ∈ List.range t, ∃ i ∈ List.range 10,
      (r+i).Coprime t := by decide +kernel
  exact interval v g hx (cert d h).1 (cert d h).2

theorem fourBases {f : Plug} {z : Fin 18} (v : Valid (board f) 14 z) (hx : 2 ≤ x) :
    ∃ j < 4, Power (board f) 14 10 (x+j) := by
  obtain ⟨d,h,g⟩ := guardPort v
  have cert : ∀ t ∈ small, 0 < t ∧ ∀ r ∈ List.range t, ∃ i ∈ List.range 4,
      (r+i).Coprime t := by decide +kernel
  exact interval v g hx (cert d h).1 (cert d h).2

theorem budgetOnly :
    cost {2,3,5,7}=17 ∧ (∀ i ∈ List.range 9, ¬ (2+i).Coprime 210) ∧
    cost {2,3}=5 ∧ (∀ i ∈ List.range 3, ¬ (2+i).Coprime 6) := by decide +kernel

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.Guard.power
#print axioms Goldbach18.Drop60.tenBases
#print axioms Goldbach18.Drop60.fourBases
#print axioms Goldbach18.Drop60.budgetOnly
