import ReverseLock
import Mathlib.NumberTheory.LSeries.PrimesInAP

/-! The reversal encounters the closed region after infinitely many
genuine first successes, even when the unprocessed suffix is arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Bridge
open Split (trialCost)

variable (c j u v : Hole)
local notation "M" => table (Slots.reverse c j u v)

theorem nextLocked {p q d : ℕ} (a : p.Prime) (b : q.Prime)
    (even : 2 ∣ p+q) (min : 3≤d) (lim : d≤q-1) (dv : d ∣ p+q) (r : Bits) :
    ∃ y, run M (view (pair p q [] (false::false::r)))
      (bothTime p q + 10 + trialCost (q-2) p) = some y ∧ Locked M y := by
  obtain ⟨x,_,bound,_,maximal,arrive⟩ :=
    nextComposite (Slots.reverse c j u v) a b (by omega) even [] r
  have high : 2≤x := by
    by_contra! h
    exact maximal d (by omega) lim dv
  have := a.two_le
  exact ⟨_,iterate_sound arrive,reverseLock c j u v high (by omega) _⟩

/-- In descending left order, right 5 is the first successful pair. -/
def FirstFive (p : ℕ) : Prop :=
  p.Prime ∧ 2 ∣ p+5 ∧ ∀ q, 2≤q → q<5 → ¬((p+5-q).Prime ∧ q.Prime)

theorem firstFiveRows (limit : ℕ) :
    ∃ p, limit<p ∧ FirstFive p ∧ 3 ∣ p+5 := by
  obtain ⟨p,gt,hp,hm⟩ :=
    Nat.forall_exists_prime_gt_and_modEq (limit+6) (by decide : 6≠0)
      (by decide : Nat.Coprime 1 6)
  change p%6=1%6 at hm
  refine ⟨p,by omega,⟨hp,by omega,?_⟩,by omega⟩
  rintro q lo hi ⟨a,b⟩
  have one := (Nat.prime_def_lt'.mp a).2
  rcases (show q=2 ∨ q=3 ∨ q=4 by omega) with rfl|rfl|rfl
  · exact one 2 (by omega) (by omega) (by omega)
  · exact one 3 (by omega) (by omega) (by omega)
  · exact (by decide : ¬Nat.Prime 4) b

/-- A single p works simultaneously for all reverse tables and all finite
right tails. No assertion that the blank tape reaches any of these pairs. -/
theorem reverseRows (limit : ℕ) :
    ∃ p, limit<p ∧ FirstFive p ∧ ∀ c j u v : Hole, ∀ r,
      ∃ y, run (table (.reverse c j u v)) (view (pair p 5 [] (false::false::r)))
        (bothTime p 5 + 10 + trialCost 3 p)=some y ∧
        Locked (table (.reverse c j u v)) y := by
  obtain ⟨p,gt,h,div⟩ := firstFiveRows limit
  exact ⟨p,gt,h,fun c j u v r =>
    nextLocked c j u v h.1 (by decide : Nat.Prime 5) h.2.1 (by decide : 3≤3)
      (by decide) div r⟩

end TM17.Bridge
#print axioms TM17.Bridge.reverseRows
