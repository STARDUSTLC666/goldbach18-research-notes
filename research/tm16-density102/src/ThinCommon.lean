import ThinCandidates
/-! The threshold is independent of the candidate functions, even when
each list is optimized after the interval has been chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM102.Thin
open Finset
open scoped Classical
noncomputable section

abbrev ClassOfRows := (ℕ → Prop) → Prop

def Common (S : ClassOfRows) :=
  ∀ c : ℕ, ∃ A : ℕ, ∀ P, S P → ∀ x n, c*tally (fun j => bit (P j)) x n ≤ n+A

def Group (S : ClassOfRows) (r : ℕ) (P : ℕ → Prop) :=
  ∃ F : ℕ → ℕ → Prop, (∀ i, i<r → S (F i)) ∧ ∀ k, P k ↔ ∃ i, i<r ∧ F i k

theorem groups {S : ClassOfRows} (h : Common S) (r : ℕ) : Common (Group S r) := by
  induction r with
  | zero =>
    intro c
    refine ⟨0,?_⟩
    rintro P ⟨F,_,e⟩ x n
    simp [tally,bit,e]
  | succ r ih =>
    intro c
    obtain ⟨a,A⟩ := ih (2*c)
    obtain ⟨b,B⟩ := h (2*c)
    refine ⟨a+b,?_⟩
    rintro P ⟨F,hf,e⟩ x n
    let Q := fun k => ∃ i, i<r ∧ F i k
    have hq : Group S r Q := ⟨F,fun i hi => hf i (by omega),fun _ => Iff.rfl⟩
    have sub : ∀ j, bit (P j) ≤ bit (Q j) + bit (F r j) := by
      intro j
      have q : P j ↔ Q j ∨ F r j := by
        rw [e]
        constructor
        · rintro ⟨i,l,u⟩
          by_cases d : i=r
          · exact Or.inr (d ▸ u)
          · exact Or.inl ⟨i,by omega,u⟩
        · rintro (⟨i,l,u⟩|u)
          · exact ⟨i,by omega,u⟩
          · exact ⟨r,by omega,u⟩
      rw [q]
      exact orBound
    have le : tally (fun j => bit (P j)) x n ≤
        tally (fun j => bit (Q j)) x n + tally (fun j => bit (F r j)) x n := by
      unfold tally
      rw [← sum_add_distrib]
      exact sum_le_sum (fun _ _ => sub _)
    have h1 := A Q hq x n
    have h2 := B (F r) (hf r (by omega)) x n
    rw [Nat.mul_assoc] at h1 h2
    have l := Nat.mul_le_mul_left c le
    rw [Nat.mul_add] at l
    omega

def single (b : ℕ) (P : ℕ → Prop) :=
  ∃ (a : ℕ → ℕ) (z : ℕ), ∀ k,
    P k ↔ eligible b (a (prev (2*k+z)) + (2*k+z-prev (2*k+z)))

theorem singles (b : ℕ) : Common (single b) := by
  intro c
  let g := fun j => bit (eligible b j)
  obtain ⟨a,A⟩ := exceptions b (4*c)
  obtain ⟨d,D⟩ := primeSparse a
  refine ⟨a+d,?_⟩
  rintro P ⟨u,z,e⟩ x n
  have le : tally (fun j => bit (P j)) x n ≤ tally (sweep g u) (2*x+z) (2*n) := by
    induction n with
    | zero => simp [tally]
    | succ n ih =>
      rw [last,Nat.mul_succ,show 2*n+2=2*n+1+1 by omega,last,last,e]
      rw [show 2*(x+n)+z = 2*x+z+2*n by omega]
      exact (Nat.add_le_add_right ih _).trans (Nat.le_add_right _ _)
  have h := resetBound g u _ _ A (2*x+z) (2*n)
  rw [Nat.mul_assoc,Nat.mul_add,Nat.mul_one] at h
  have h1 := D (2*x+z) (2*n)
  have h2 := Nat.mul_le_mul_left c le
  omega

theorem commonThreshold (b r w C : ℕ) :
    ∃ L : ℕ, ∀ (f : ℕ → ℕ → ℕ), (∀ p i, i<r → f p i ≤ p) →
      ∀ x n : ℕ, L ≤ n →
      C * tally (fun k => bit (opportunity f b r w k)) x n < n := by
  obtain ⟨A,a⟩ := groups (groups (singles b) r) w (2*C)
  refine ⟨A+1,?_⟩
  intro f low x n hn
  have family : Group (Group (single b) r) w (opportunity f b r w) := by
    refine ⟨fun t k => ∃ i, i<r ∧ eligible b (right f i (k+t)),?_,fun _ => Iff.rfl⟩
    intro t _
    refine ⟨fun i k => eligible b (right f i (k+t)),?_,fun _ => Iff.rfl⟩
    intro i hi
    refine ⟨fun p => p+2-f p i,2*t+2,?_⟩
    intro k
    simp only [right]
    rw [show 2*(k+t)+2=2*k+(2*t+2) by omega]
    have le := prevLe (2*k+(2*t+2))
    have h := low (prev (2*k+(2*t+2))) i hi
    apply iff_of_eq
    congr 1
    omega
  have lim := a _ family x n
  rw [Nat.mul_assoc] at lim
  omega

end
end TM102.Thin
#print axioms TM102.Thin.commonThreshold
