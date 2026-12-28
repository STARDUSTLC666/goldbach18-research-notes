import Sieve56
/-! Exact domain of the finite tests and a conditional ordinary rule. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Port56
variable {p q : ℕ}
abbrev engine (b : Bool) := board (filterRows b)
theorem allows (b : Bool) (hp : p.Prime) : accept b p := by
  by_cases h : p<6
  · interval_cases p <;> cases b <;> unfold accept mode <;> revert hp <;> decide +kernel
  have g : 2 ≤ mode b ∧ mode b<6 := by cases b <;> decide +kernel
  refine .inr (.inr (.inr ⟨by omega,?_⟩))
  intro hm
  have d := (Nat.dvd_prime hp).mp (Nat.dvd_of_mod_eq_zero hm)
  omega

theorem accepts_two (b : Bool) : accept b 2 := Or.inl rfl

theorem grow (b : Bool) (hp : p.Prime) (hq : q.Prime) :
    reaches (engine b) (pair 14 p q) (pair 14 (p+q) 2) :=
  ((works b).updates p q hp.two_le hq.two_le).1 ⟨allows b hp, allows b hq⟩

def caught (b : Bool) (n : ℕ) : Prop := n=4 ∨ (6≤n ∧ mode b ∣ n)

theorem down (b : Bool) (hp : 2≤p) (hq : 2≤q) (h : caught b p ∨ caught b q) :
    reaches (engine b) (pair 14 p q) (pair 14 (p-1) (q+1)) := by
  apply ((works b).updates p q hp hq).2
  unfold caught at h
  simp only [Nat.dvd_iff_mod_eq_zero] at h
  unfold accept
  omega

theorem exact_small (hp : 2≤p) (h : p<25) :
    (accept false p ∧ accept true p) ↔ p.Prime := by
  interval_cases p <;> unfold accept mode <;> decide +kernel

theorem split (b : Bool) (n : ℕ) (h : 4≤n) :
    ∃ a, 2≤a ∧ a≤n-2 ∧ accept b a ∧ accept b (n-a) := by
  by_cases x : accept b (n-2)
  · exact ⟨2,le_rfl,by omega,accepts_two b,x⟩
  by_cases y : accept b (n-3) ∧ 5≤n
  · exact ⟨3,by decide,by omega,Or.inr (Or.inl rfl),y.1⟩
  refine ⟨5,by decide,?_,Or.inr (Or.inr (Or.inl rfl)),?_⟩ <;>
    unfold accept at * <;> cases b <;> simp only [mode,Bool.false_eq_true,↓reduceIte] at * <;> omega

theorem seek (b : Bool) (p q : ℕ) (hp : 2≤p) (hq : 2≤q)
    (x : ∃ a, 2≤a ∧ a≤p ∧ accept b a ∧ accept b (p+q-a)) :
    reaches (engine b) (pair 14 p q) (pair 14 (p+q) 2) := by
  by_cases u : accept b p ∧ accept b q
  · exact ((works b).updates p q hp hq).1 u
  obtain ⟨a,lo,hi,f,g⟩ := x
  have l : a<p := by
    by_contra! z
    rw [show a=p by omega,show p+q-p=q by omega] at g
    exact u ⟨(show p=a by omega).symm ▸ f,g⟩
  have eq : p-1+(q+1)=p+q := by omega
  have r := seek b (p-1) (q+1) (by omega) (by omega) ⟨a,lo,by omega,f,by rwa [eq]⟩
  rw [eq] at r
  exact (((works b).updates p q hp hq).2 u).trans r
termination_by p

theorem climb (b : Bool) (p : ℕ) (h : 2≤p) :
    reaches (engine b) (pair 14 p 2) (pair 14 (p+2) 2) := by
  apply seek b p 2 h le_rfl
  have x := split b (p+2) (by omega)
  rwa [Nat.add_sub_cancel] at x

end Goldbach18.Port56
#print axioms Goldbach18.Port56.grow
#print axioms Goldbach18.Port56.down
#print axioms Goldbach18.Port56.exact_small
#print axioms Goldbach18.Port56.climb
