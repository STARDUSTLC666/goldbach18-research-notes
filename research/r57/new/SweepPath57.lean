import Mathlib
/-! Length pumping with fixed endpoints. Transition relations may be
nondeterministic. A collision in one concrete witness suffices. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Sweep57

def Path {α : Type} (R : α → α → Prop) (n : ℕ) (x y : α) : Prop :=
  ∃ f : ℕ → α, f 0 = x ∧ f n = y ∧ ∀ i, i < n → R (f i) (f (i+1))

variable {α : Type} {R : α → α → Prop} {x y z : α} {n m : ℕ}

lemma Path.join (l : Path R n x y) (r : Path R m y z) : Path R (n+m) x z := by
  obtain ⟨f, h0, h, step⟩ := l
  obtain ⟨g, h', hm, step'⟩ := r
  let t (i : ℕ) := if i ≤ n then f i else g (i-n)
  have left (i : ℕ) (le : i ≤ n) : t i = f i := ite_eq_left le
  have right (i : ℕ) (le : n ≤ i) : t i = g (i-n) := by
    rcases le.eq_or_lt with rfl|hl
    · rw [left _ le_rfl, h, Nat.sub_self, h']
    · exact ite_eq_right hl.not_ge
  refine ⟨t, (left _ (Nat.zero_le n)).trans h0, ?_, ?_⟩
  · rw [right _ (by omega),Nat.add_sub_cancel_left,hm]
  intro i hi
  by_cases a : i < n
  · rw [left _ a.le, left _ a]
    exact step i a
  rw [right _ (by omega), right _ (by omega), show i+1-n=i-n+1 by omega]
  exact step' _ (by omega)

lemma Path.times (p : Path R n x x) (c : ℕ) : Path R (c*n) x x := by
  induction c with
  | zero => exact ⟨fun _ => x,rfl,rfl,by simp⟩
  | succ c ih =>
    rw [Nat.succ_mul]
    exact ih.join p

lemma segment (f : ℕ → α) (e : ∀ i, i < n → R (f i) (f (i+1)))
    {a b : ℕ} (l : a ≤ b) (h : b ≤ n) :
    Path R (b-a) (f a) (f b) := by
  refine ⟨fun i => f (a+i), by simp, ?_, ?_⟩
  · exact congrArg f (Nat.add_sub_of_le l)
  intro i hi
  dsimp only
  rw [← Nat.add_assoc]
  exact e _ (by omega)

theorem pump [Fintype α] (p : Path R n x y) (wide : Fintype.card α ≤ n) :
    ∃ d, 0 < d ∧ d ≤ Fintype.card α ∧ ∀ c, Path R (n+c*d) x y := by
  obtain ⟨f, rfl, rfl, e⟩ := p
  obtain ⟨u,v,ne,eq⟩ := Fintype.exists_ne_map_eq_of_card_lt
    (fun i : Fin (Fintype.card α + 1) => f i.val) (by simp)
  obtain ⟨i,j,lt,le,h⟩ : ∃ i j : ℕ, i < j ∧ j ≤ Fintype.card α ∧ f i = f j := by
    rcases lt_or_gt_of_ne ne with h|h
    · exact ⟨_,_,h,Nat.lt_succ_iff.mp v.isLt,eq⟩
    · exact ⟨_,_,h,Nat.lt_succ_iff.mp u.isLt,eq.symm⟩
  have mid := segment f e lt.le (le.trans wide)
  have loop : Path R (j-i) (f i) (f i) := by rwa [← h] at mid
  have left := segment f e (Nat.zero_le i) (by omega)
  have right := segment f e (show j ≤ n by omega) le_rfl
  refine ⟨j-i,by omega,by omega,fun c => ?_⟩
  have z := ((left.join (loop.times c)).join mid).join right
  rw [show n + c * (j-i) = i-0+c*(j-i)+(j-i)+(n-j) by omega]
  exact z

end Goldbach18.Sweep57
#print axioms Goldbach18.Sweep57.Path.join
#print axioms Goldbach18.Sweep57.pump
