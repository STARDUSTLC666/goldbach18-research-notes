import DropPanel60
/-! A base of three right parameters, one of them 25. The smallest
possible maximum is 97, with an explicit uniqueness certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Drop60
open Finset
variable {T : Finset ℕ} {d q b : ℕ}

lemma twoSources (h : Supports {25,q,b} d)
    (nq : ¬q.Prime) (bp : b.Prime) :
    (25 < b ∧ d ∣ b-25) ∨ d ∣ b-q := by
  obtain ⟨i,u,j,v,_,lt,n,p,e⟩ := h
  have nf : ¬Nat.Prime 25 := by decide +kernel
  simp only [mem_insert,mem_singleton] at u v
  have eq : j=b := by
    rcases v with rfl|rfl|r
    · exact (nf p).elim
    · exact (nq p).elim
    exact r
  subst j
  rcases u with rfl|rfl|rfl
  · exact .inl ⟨lt,e⟩
  · exact .inr e
  exact (n bp).elim

lemma constraints (lo : 10 ≤ q) (lt : q < b) (hi : b ≤ 97)
    (p : b.Prime) (ten : 10 ∣ b-q)
    (seven : (25 < b ∧ 7 ∣ b-25) ∨ 7 ∣ b-q)
    (twelve : (25 < b ∧ 12 ∣ b-25) ∨ 12 ∣ b-q) :
    q=27 ∧ b=97 := by
  have t1 : b≠74 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 74) p
  have t2 : b≠81 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 81) p
  have t3 : b≠88 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 88) p
  have t4 : b≠95 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 95) p
  have t5 : b≠85 := by rintro rfl;exact (by decide +kernel : ¬Nat.Prime 85) p
  rcases seven with u|u <;> rcases twelve with v|v
  · have e : 84 ∣ b-25 := Nat.lcm_dvd u.2 v.2
    omega
  · have e : 60 ∣ b-q := Nat.lcm_dvd ten v
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) e
    omega
  · have e : 70 ∣ b-q := Nat.lcm_dvd ten u
    have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) e
    omega
  have e : 420 ∣ b-q := Nat.lcm_dvd (Nat.lcm_dvd ten u) v
  have := Nat.le_of_dvd (Nat.sub_pos_of_lt lt) e
  omega

theorem triple (include25 : 25 ∈ T) (few : T.card ≤ 3) (limit : ∀ n ∈ T, n ≤ 97) :
    Covers T ↔ T=({25,27,97} : Finset ℕ) := by
  constructor
  · intro h
    obtain ⟨seven,⟨q,u,b,v,lo,lt,n,p,ten⟩,twelve⟩ := characterized.mp h
    have ne : q≠25 := by
      rintro rfl
      have e : 5 ∣ b := by omega
      have := (Nat.dvd_prime p).mp e
      omega
    have bn : b≠25 := by rintro rfl; exact (by decide +kernel : ¬Nat.Prime 25) p
    have eq : ({25,q,b} : Finset ℕ) = T := by
      apply eq_of_subset_of_card_le
      · intro x hx
        simp only [mem_insert,mem_singleton] at hx
        rcases hx with rfl|rfl|rfl <;> assumption
      rw [card_insert_of_notMem (by simp [Ne.symm ne,Ne.symm bn]),
        card_insert_of_notMem (by simp [lt.ne]),card_singleton]
      exact few
    have hi := limit b v
    rw [←eq] at seven twelve
    obtain ⟨rfl,rfl⟩ := constraints lo lt hi p ten
      (twoSources seven n p) (twoSources twelve n p)
    exact eq.symm
  rintro rfl
  exact characterized.mpr (by decide +kernel)

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.triple
