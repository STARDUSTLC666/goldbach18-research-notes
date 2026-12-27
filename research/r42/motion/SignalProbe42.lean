import SignalCount42
/-! Positive certificates. At a given D tape the set of inspected cells is
allowed to be adaptive. The entire right side and the control are free. -/
set_option autoImplicit false
set_option maxHeartbeats 1100000
namespace New18.Room.Probe42
open Finset Fork41
variable {x y : FullConf} {k m j : ℕ} {S : Finset ℕ}

def alike (x y : FullConf) (S : Finset ℕ) :=
  y.1=x.1 ∧ (∀ i : ℤ, 0 ≤ i → y.2 i=x.2 i) ∧
  ∀ j ∈ S, y.2 (-(j:ℤ))=x.2 (-(j:ℤ))

def certificate (x : FullConf) (S : Finset ℕ) :=
  ∀ y, alike x y S → ∀ m : ℕ, 0<m → ¬Word y m

theorem must_see (h : corridor k x) (p : 0<k) (a : certificate x S) : k ∈ S := by
  by_contra b
  apply a (carve x k) ⟨rfl,other_side h p,?_⟩ k p (forced h.1)
  intro j l
  by_contra z
  have g := (one_bit h p _).mp z
  exact b ((show j=k by omega) ▸ l)

theorem change (h : corridor k x) (p : 0<m) (l : m≤k) (a : certificate x S) :
    (m ∈ S ∧ m≤k+3) ∨ (m+4 ∈ S ∧ m+4≤k+3) ∨ (m+5 ∈ S ∧ m+5≤k+3) := by
  by_contra! b
  apply a (carve x m) ⟨rfl,other_side h p,?_⟩ m p (forced h.1)
  intro j u
  apply Bool.eq_iff_iff.mpr
  rw [carved,h.2]
  have c : j=m → k+3<j := fun e => e.symm ▸ b.1 (e ▸ u)
  have d : j=m+4 → k+3<j := fun e => e.symm ▸ b.2.1 (e ▸ u)
  have f : j=m+5 → k+3<j := fun e => e.symm ▸ b.2.2 (e ▸ u)
  omega

private def bits (S : Finset ℕ) (k j : ℕ) :=
  decide (j+1 ∈ S ∧ j+1≤k+3)

private lemma footprint (h : corridor k x) (a : certificate x S) :
    covers k (bits S k) := by
  refine ⟨by simp [bits],by simp [bits],?_⟩
  intro j l
  simp only [bits,decide_eq_true_eq]
  exact change h (m:=j+1) (by omega) l a

private lemma count_left (k : ℕ) (S : Finset ℕ) :
    reads (bits S k) (k+3) ≤ (S.filter (fun j => j≤k+3)).card := by
  let D := (range (k+3)).filter (fun j => j+1 ∈ S ∧ j+1≤k+3)
  have e : reads (bits S k) (k+3)=D.card := by
    rw [reads,show D=(range (k+3)).filter (fun j => j+1 ∈ S ∧ j+1≤k+3) by rfl,card_filter]
    apply sum_congr rfl
    intro j _
    by_cases v : j+1 ∈ S ∧ j+1≤k+3
    · simp only [bits,v];rfl
    simp only [bits,v,decide_false,ite_false];rfl
  rw [e]
  apply card_le_card_of_injOn (fun j => j+1)
  · intro j u
    exact mem_filter.mpr (mem_filter.mp u).2
  intro i _ j _ g
  exact Nat.succ.inj g

/-- The true run alone is insufficient. The first observed zero could be
the separator of a longer word. A second zero is required beyond it. -/
theorem two_outside (h : corridor k x) (a : certificate x S) :
    2 ≤ (S.filter (fun j => ¬j≤k+3)).card := by
  let T := S.filter (fun j => ¬j≤k+3)
  by_contra l
  have one : T.card≤1 := by exact Nat.le_of_lt_succ (lt_of_not_ge l)
  have v : ∃ m, k+3<m ∧ ∀ j ∈ T, j=m := by
    by_cases r : T.Nonempty
    · obtain ⟨m,u⟩ := r
      exact ⟨m,lt_of_not_ge (mem_filter.mp u).2,fun _ w => card_le_one.mp one _ w _ u⟩
    exact ⟨k+4,by omega,fun j w => (r ⟨j,w⟩).elim⟩
  obtain ⟨m,f,z⟩ := v
  apply a (carve x m) ⟨rfl,other_side h (by omega),?_⟩ m (by omega) (forced h.1)
  intro j g
  have y : ¬j≤k+3 → j=m := fun d => z j (mem_filter.mpr ⟨g,d⟩)
  apply Bool.eq_iff_iff.mpr
  rw [carved,h.2]
  omega

theorem necessity (h : corridor k x) (p : 8≤k) (a : certificate x S) :
    k ∈ S ∧ (k+2)/3+3 ≤ S.card := by
  have e := probe_bound p (footprint h a)
  have r := count_left k S
  have u := two_outside h a
  have d : (S.filter (fun j => j≤k+3)).card +
      (S.filter (fun j => ¬j≤k+3)).card=S.card := card_filter_add_card_filter_not _
  exact ⟨must_see h (by omega) a,by omega⟩

end New18.Room.Probe42
#print axioms New18.Room.Probe42.must_see
#print axioms New18.Room.Probe42.two_outside
#print axioms New18.Room.Probe42.necessity
