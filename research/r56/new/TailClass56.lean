import TailThree56
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {p q a b t i j : ℕ} {P : ℕ → Prop}

def escapesB (p q : ℕ) := witnessB p q ∧ ((p+q)%2=0 ∨ 12≤p+q)

theorem halts_B (h : Test f B) (hp : 1≤p) (hq : 2≤q) (bad : ¬escapesB p q) :
    ∃ l, (l=p+q ∨ l=11) ∧ reaches (board f) (pair 14 p q) (output 17 l) := by
  by_cases y : witnessB p q
  · have e := (three_tests hq).mpr y
    have d : p+q≠11 := by
      intro a
      unfold witnessB at y
      rw [a] at y
      unfold B at y
      omega
    have u : ¬((p+q)%2=0 ∨ 12≤p+q) := fun g => bad ⟨y,g⟩
    have l : 4≤p+q := by unfold witnessB at y;omega
    exact ⟨11,.inr rfl,(accepts h hq e).trans (stop_small_B h l (by omega) (by omega))⟩
  exact ⟨_,.inl rfl,rejects h hp hq ((three_tests hq).not.mpr y)⟩

theorem climbs_B (h : Test f B) (hq : 2≤q) (s : escapesB p q) (i : ℕ) :
    reaches (board f) (pair 14 p q) (pair 14 (p+q+2*i) 2) := by
  obtain ⟨y,g⟩ := s
  have l : 4≤p+q := by unfold witnessB at y;omega
  induction i with
  | zero => exact accepts h hq ((three_tests hq).mpr y)
  | succ i ih =>
    rw [show p+q+2*(i+1)=p+q+2*i+2 by omega]
    exact ih.trans (continues_B h (by omega) (by omega))

lemma strict_B (h : Test f B) (hq : 2≤q) (s : escapesB p q) (lt : i<j) :
    run (board f) (pair 14 p q) i ≠ run (board f) (pair 14 p q) j := by
  classical
  intro e
  obtain ⟨t,_,g⟩ := climbs_B h hq s j
  have path : ∃ m, run (board f) (pair 14 p q) m=some (pair 14 (p+q+2*j) 2) := ⟨t,g⟩
  have v := Nat.find_spec path
  have hi : j ≤ Nat.find path := by
    by_contra! a
    have w := Twin33.growth v ((p:ℤ)+q+2) (by omega)
      (by intro i u;apply decide_eq_false;omega)
      ((↑(p+q+2*j:ℕ):ℤ)+(2:ℕ)+2) (by omega)
    rw [Twin33.pair_tail] at w
    contradiction
  cases c : run (board f) (pair 14 p q) j with
  | none =>
    obtain ⟨w,d⟩ := Nat.exists_eq_add_of_le hi
    rw [d,run_add,c] at v
    contradiction
  | some y =>
    obtain ⟨r,u,w⟩ := shorter (e.trans c) c lt v hi
    exact u.not_ge (Nat.find_min' path w)

theorem injective_pair_B (h : Test f B) (hp : 1≤p) (hq : 2≤q) :
    Function.Injective (run (board f) (pair 14 p q)) ↔ escapesB p q := by
  constructor
  · intro u
    by_contra bad
    obtain ⟨l,_,t,_,g⟩ := halts_B h hp hq bad
    have e : run (board f) (pair 14 p q) (t+1)=none := by
      change (run (board f) (pair 14 p q) t).bind (step (board f))=_
      rw [g]
      exact halt f l
    have r : run (board f) (pair 14 p q) (t+1+1)=none := by rw [run_add,e];rfl
    have := u (e.trans r.symm)
    omega
  intro y i j e
  exact le_antisymm (le_of_not_gt fun v => strict_B h hq y v e.symm)
    (le_of_not_gt fun v => strict_B h hq y v e)

theorem forever_pair_B (h : Test f B) (hp : 1≤p) (hq : 2≤q) :
    (∀ t, run (board f) (pair 14 p q) t ≠ none) ↔ escapesB p q := by
  constructor
  · intro u
    by_contra bad
    obtain ⟨l,_,t,_,g⟩ := halts_B h hp hq bad
    apply u (t+1)
    change (run (board f) (pair 14 p q) t).bind (step (board f))=_
    rw [g]
    exact halt f l
  intro y t e
  apply strict_B h hq y (show t<t+1 by omega)
  rw [run_add,e]
  rfl

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.halts_B
#print axioms Goldbach18.Port56Tail.climbs_B
#print axioms Goldbach18.Port56Tail.strict_B
#print axioms Goldbach18.Port56Tail.injective_pair_B
#print axioms Goldbach18.Port56Tail.forever_pair_B
