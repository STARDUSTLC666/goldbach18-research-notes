import SeedFront57
/-! Arbitrary finite sums of repeat distances can be realized by processing
the rightmost endpoints first, including nested and intersecting intervals. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

abbrev Repeats := ℤ → ℤ → Prop

def gap (t : ℤ × ℤ) := (t.2-t.1).toNat

def Combo (R : Repeats) (u : ℕ) : Prop :=
  ∃ l : List (ℤ × ℤ), (∀ t ∈ l, R t.1 t.2) ∧ (l.map gap).sum = u

variable {R : Repeats}

lemma Combo.zero : Combo R 0 := ⟨[],by simp,by simp⟩

lemma Combo.single (e : R i j) : Combo R (j-i).toNat := by
  exact ⟨[(i,j)],by simpa using e,by simp [gap]⟩

lemma Combo.add (h : Combo R u) (g : Combo R v) : Combo R (u+v) := by
  obtain ⟨l,ml,sl⟩ := h
  obtain ⟨r,mr,sr⟩ := g
  refine ⟨l++r,?_,by simp [sl,sr]⟩
  intro t ht
  rcases List.mem_append.mp ht with f|f
  · exact ml t f
  · exact mr t f

lemma Combo.mul (h : Combo R u) (v : ℕ) : Combo R (u*v) := by
  induction v with
  | zero => rw [Nat.mul_zero]; exact .zero
  | succ v ih => rw [Nat.mul_succ]; exact ih.add h

theorem Combo.fold (h : Combo R u) (Q : ℤ → ℕ → Prop)
    (start : ∀ j, Q j 0) (weaken : ∀ j i m, i ≤ j → Q j m → Q i m)
    (step : ∀ i j m, R i j → Q j m → Q j (m+(j-i).toNat))
    {B₀ : ℤ} (lo : ∀ i j, R i j → B₀ ≤ j) : Q B₀ u := by
  let cmp (x y : ℤ × ℤ) := decide (x.2 ≤ y.2)
  have aux (l : List (ℤ × ℤ)) (m : ∀ t ∈ l, R t.1 t.2)
      (s : l.Pairwise (fun x y => cmp x y = true))
      (B : ℤ) (low : ∀ t ∈ l, B ≤ t.2) : Q B (l.map gap).sum := by
    induction l generalizing B with
    | nil => simp only [List.map_nil,List.sum_nil]; exact start _
    | cons t l ih =>
      obtain ⟨h1,h2⟩ := List.pairwise_cons.mp s
      have old := ih (fun x hx => m x (by simp [hx])) h2 t.2
        (fun x hx => of_decide_eq_true (h1 x hx))
      have add := step _ _ _ (m t (by simp)) old
      rw [List.map_cons,List.sum_cons,Nat.add_comm]
      exact weaken _ _ _ (low t (by simp)) add
  obtain ⟨l,m,rfl⟩ := h
  have perm := List.mergeSort_perm l cmp
  rw [←(perm.map gap).sum_eq]
  apply aux _ (fun x hx => m x (perm.mem_iff.mp hx))
  · apply List.pairwise_mergeSort
    · simp only [cmp,decide_eq_true_eq]
      intros
      omega
    · simp only [cmp,Bool.or_eq_true,decide_eq_true_eq]
      intros
      omega
  intro t ht
  exact lo _ _ (m _ (perm.mem_iff.mp ht))

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Combo.fold

