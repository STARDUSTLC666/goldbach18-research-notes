import Probe65
/-! Exact deterministic unary state complexity on the two finite intervals.
States start at right argument q = 2, so no states are charged for any
fixed header or for the first two symbols. -/
set_option autoImplicit false
set_option maxHeartbeats 5200000
set_option maxRecDepth 9000
namespace Goldbach18.Split65
open Cross49
variable {k N w r i j t : ℕ} {M : Machine k} {o z : Fin k} {D : ℕ → Prop}

/-- A finite classifier is only constrained on q = 2 through N.
Its output can be an arbitrary function of the state. -/
def Unary (r N : ℕ) (D : ℕ → Prop) :=
  ∃ (s : ℕ → Fin r) (next : Fin r → Fin r) (out : Fin r → Prop),
    (∀ q, 2≤q → q<N → s (q+1)=next (s q)) ∧
    (∀ q, 2≤q → q≤N → (D q ↔ out (s q)))

/-- A bounded suffix distinguishes the length i+2 from j+2 by primality. -/
def Witness (w N : ℕ) :=
  ∀ i j : Fin w, i.val < j.val →
    ∃ t ∈ List.range (N+1), j.val+2+t≤N ∧
      ¬ ((i.val+2+t).Prime ↔ (j.val+2+t).Prime)

instance (w N : ℕ) : Decidable (Witness w N) := by unfold Witness;infer_instance

lemma carry {s : ℕ → Fin r} {next : Fin r → Fin r}
    (step : ∀ q, 2≤q → q<N → s (q+1)=next (s q))
    (lo : 2 ≤ i) (mid : i ≤ j) (hi : j+t≤N) (e : s i=s j) :
    s (i+t)=s (j+t) := by
  induction t with
  | zero => exact e
  | succ t ih =>
    rw [←Nat.add_assoc,←Nat.add_assoc,step _ (by omega) (by omega),
      step (j+t) (by omega) (by omega),ih (by omega)]

theorem need (a : Unary r N D) (spec : ∀ q, 2≤q → q≤N → (D q ↔ q.Prime))
    (sep : Witness w N) : w≤r := by
  obtain ⟨s,next,out,step,read⟩ := a
  have ne (i j : Fin w) (lt : i.val < j.val) : s (i.val+2) ≠ s (j.val+2) := by
    intro eq
    obtain ⟨t,_,hi,bad⟩ := sep i j lt
    have e := carry (i:=i.val+2) (j:=j.val+2) (t:=t) step (by omega) (by omega) hi eq
    apply bad
    rw [←spec _ (by omega) (by omega),←spec (j.val+2+t) (by omega) hi,
      read _ (by omega) (by omega),read _ (by omega) hi,e]
  have inj : Function.Injective (fun i : Fin w => s (i.val+2)) := by
    intro i j h
    rcases lt_trichotomy i.val j.val with l|l|l
    · exact (ne i j l h).elim
    · exact Fin.ext l
    exact (ne j i l h.symm).elim
  simpa using Fintype.card_le_of_injective _ inj

theorem eight : Witness 8 24 := by decide +kernel
theorem twenty : Witness 20 25 := by decide +kernel

theorem rightCost (flow : Flow M o z) (a : Unary r N D)
    (gate : ∀ q, 2≤q → q≤N → Gate M o 2 q (D q))
    (ok : ∀ q, 2≤q → q≤N → Good M o 2 q) (sep : Witness w N) : w≤r :=
  need a (fun q l u => atTwo flow l (gate q l u) (ok q l u)) sep

theorem barrier (flow : Flow M o z) (a : Unary r 25 D)
    (gate : ∀ q, 2≤q → q≤25 → Gate M o 2 q (D q)) (small : r≤19) :
    ∃ q, 2≤q ∧ q≤25 ∧ ¬Good M o 2 q := by
  by_contra! h
  have := rightCost flow a gate h twenty
  omega

end Goldbach18.Split65
#print axioms Goldbach18.Split65.carry
#print axioms Goldbach18.Split65.need
#print axioms Goldbach18.Split65.eight
#print axioms Goldbach18.Split65.twenty
#print axioms Goldbach18.Split65.rightCost
#print axioms Goldbach18.Split65.barrier
