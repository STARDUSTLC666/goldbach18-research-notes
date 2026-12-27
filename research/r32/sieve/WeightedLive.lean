import WeightedPower
/-! Contraposition at the least failed depth, valid for all even inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option exponentiation.threshold 200000
namespace Gold32
open Frontier
variable {n u q : ℕ}

private theorem live_from_last (ev : n%2=0) (hu : 2≤u)
    (size : 2^4039*(2^4039*u^39)^q ≤ n^(8*(q+1)))
    (b : ∀ v, Last n v → n^(8*(q+1)) < 2^4039*(2^4039*v^39)^q) : Live u n := by
  classical
  have hn : 4≤n := by
    by_contra! h
    apply size.not_gt
    have v : n^8<2^4039 := (Nat.pow_le_pow_left h.le _).trans_lt (by decide +kernel)
    have w : 2^4039 ≤ 2^4039*u^39 := Nat.le_mul_of_pos_right _ (by positivity)
    calc
      n^(8*(q+1)) = (n^8)^(q+1) := pow_mul _ _ _
      _ < (2^4039)^(q+1) := (Nat.pow_lt_pow_iff_left (Nat.succ_ne_zero q)).mpr v
      _ ≤ _ := by rw [pow_succ'];exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left w _)
  by_contra h
  have ex : ∃ v, ¬Live v n := ⟨u,h⟩
  let v := Nat.find ex
  have stop : ¬Live v n := Nat.find_spec ex
  have vu : v≤u := Nat.find_min' ex h
  have hv : 0<v := by
    by_contra! z
    exact stop (live_mono (survives ev hn) (show v≤569 by omega))
  have l : Last n v := ⟨by
    by_contra prior
    exact Nat.find_min ex (show v-1<v by omega) prior,stop⟩
  exact size.not_gt ((b v l).trans_le (Nat.mul_le_mul_left _
    (Nat.pow_le_pow_left (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left vu _)) _)))

theorem live_spread (ev : n%2=0) (hu : 2≤u)
    (size : 2^4039*(2^4039*u^39)^(2*390000) ≤ n^(8*(2*390000+1))) :
    Live u n :=
  live_from_last ev hu size (fun _ l => upper_spread ev l)

theorem live_spread_three (ev : n%2=0) (hu : 2≤u) (h3 : n%3=0)
    (size : 2^4039*(2^4039*u^39)^(2*195000) ≤ n^(8*(2*195000+1))) :
    Live u n :=
  live_from_last ev hu size (fun _ l => upper_spread_three ev l h3)

end Gold32
#print axioms Gold32.live_spread
#print axioms Gold32.live_spread_three
