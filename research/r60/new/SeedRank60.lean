import SeedBarrier60
/-! Returning right from a fresh blank has a fixed time depending
only on the state. Nested excursions on different tapes share one
strictly decreasing rank. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


variable {s d : Fin k}

def Exit (M : Machine k) (s : Fin k) (n : ℕ) : Prop :=
  ∃ w, Visit M (blank s) 1 n w

def Good (M : Machine k) (s : Fin k) := ∃ n, Exit M s n

noncomputable def rank (M : Machine k) (s : Fin k) : ℕ := by
  classical
  exact if h : Good M s then Nat.find h else 0

lemma Good.witness (h : Good M s) : Exit M s (rank M s) := by
  classical
  unfold rank
  rw [dite_eq_left h]
  exact Nat.find_spec h

lemma Exit.value (h : Exit M s n) : rank M s=n := by
  have g : Good M s := ⟨n,h⟩
  obtain ⟨_,w⟩ := g.witness
  obtain ⟨_,u⟩ := h
  exact (w.unique u).1

lemma Agree.swap (h : Agree x y i) : Agree y x i :=
  ⟨h.1.symm,fun j e => (h.2 j e).symm⟩

theorem blank_return (v : Valid M o z) {start : Config k} (src : Source o start)
    (g : run M start n=some x) (fresh : Agree x (blank s) 1) : Good M s := by
  obtain ⟨t,_,e⟩ := escape v src g 1 (by decide)
  exact ⟨t,parallel e fresh⟩

def Jump (M : Machine k) (s d : Fin k) : Prop :=
  ∃ x y n r, 0 < n ∧ 1 ≤ r ∧ Agree x (blank s) 1 ∧
    Under M x 1 n y r ∧ Agree y (blank d) 1

theorem pay (good : Good M s) (a : Agree x (blank s) 1) (g : Under M x 1 n y i)
    (h : 1 ≤ i) (b : Agree y (blank d) 1) :
    Good M d ∧ (rank M d : ℤ)+n+(i-1) ≤ rank M s := by
  obtain ⟨_,visit⟩ := good.witness
  obtain ⟨_,first⟩ := parallel visit a.swap
  obtain ⟨t,eq,rest⟩ := g.delay first
  obtain ⟨u,_,mid⟩ := earlier rest (by decide : (0:ℤ) ≤ 1) h
  have low := mid.delay rest h
  have ex : Exit M d u := parallel mid b
  exact ⟨⟨u,ex⟩,by rw [ex.value];omega⟩

theorem Jump.lt (good : Good M s) (edge : Jump M s d) :
    Good M d ∧ rank M d < rank M s := by
  obtain ⟨_,_,_,_,pos,h,a,g,b⟩ := edge
  obtain ⟨p,q⟩ := pay good a g h b
  exact ⟨p,by omega⟩

variable {f : ℕ → Fin k}

theorem no_chain (first : Good M (f 0))
    (h : ∀ i, i < n → Jump M (f i) (f (i+1))) :
    n < k ∧ ∀ i j, i < j → j ≤ n → rank M (f j) < rank M (f i) := by
  have ok (i : ℕ) (l : i ≤ n) : Good M (f i) := by
    induction i with
    | zero => exact first
    | succ i ih => exact ((h i l).lt (ih (by omega))).1
  have drop (i j : ℕ) (ij : i < j) (hi : j ≤ n) : rank M (f j) < rank M (f i) := by
    induction j with
    | zero => omega
    | succ j ih =>
      have D := ((h j hi).lt (ok j (by omega))).2
      rcases eq_or_lt_of_le (Nat.le_of_lt_succ ij) with e|e
      · subst j;exact D
      exact lt_trans D (ih e (by omega))
  refine ⟨?_,drop⟩
  have inj : Function.Injective (fun i : Fin (n+1) => f i) := by
    intro i j e
    have same : rank M (f i)=rank M (f j) := congrArg (rank M) e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with lt|eq|gt
    · have := drop i j lt (by omega)
      omega
    · exact eq
    have := drop j i gt (by omega)
    omega
  simpa using Fintype.card_le_of_injective _ inj

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.blank_return
#print axioms Goldbach18.Seed60.pay
#print axioms Goldbach18.Seed60.no_chain
