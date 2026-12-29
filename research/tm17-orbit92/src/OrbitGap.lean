import OrbitLines
import Mathlib.Data.Nat.Factorial.Basic
import Mathlib.Data.Nat.Find
/-! Arithmetic adapted from LatchGap. Every even start has a first composite right term.
This uses elementary factorial gaps, not an assumption on prime pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Orbit
variable {n k : ℕ}

def First (n k : ℕ) := ¬Good (n+2*k) ∧ ∀ j<k, Good (n+2*j)

theorem factorialGap (n : ℕ) :
    ∃ b, n≤b ∧ 2∣b ∧ 6≤b ∧ ∀ i : ℕ, 2≤i → i≤7 → ¬(b+i).Prime := by
  let b := (n+8).factorial
  have large : n+8≤b := Nat.self_le_factorial _
  refine ⟨b,by omega,Nat.dvd_factorial (by decide) (by omega),by omega,?_⟩
  intro i lo hi
  have dv : i∣b := Nat.dvd_factorial (by omega) (by omega)
  exact Nat.not_prime_of_dvd_of_lt ((Nat.dvd_add_right dv).mpr (dvd_refl _)) lo (by omega)

theorem blocker (n : ℕ) :
    ∃ m, n≤m ∧ 2∣m ∧ ¬Good m := by
  obtain ⟨b,lo,ev,large,gap⟩ := factorialGap n
  obtain ⟨pr,_,size,_⟩ := peakInfo (p:=b+1) (by omega)
  have eq (i : ℕ) (h : 6≤i) (hi : i≤10) : A (b+i)=peak (b+1) := by
    obtain ⟨a,_,c,e,m⟩ := data (n:=b+i) (by omega)
    apply le_antisymm
    · apply (peakInfo (p:=b+1) (by omega)).2.2.2 _ a
      by_contra! bad
      apply gap (A (b+i)-b) (by omega) (by omega)
      rwa [show b+(A (b+i)-b)=A (b+i) by omega]
    exact m _ pr (by omega)
  have ex : ∃ i : ℕ, 6≤i ∧ i≤10 ∧ 2∣i ∧ 3∣b+i-peak (b+1) := by
    by_cases e : 3∣b+6-peak (b+1)
    · exact ⟨6,by omega,by omega,by decide,e⟩
    by_cases f : 3∣b+8-peak (b+1)
    · exact ⟨8,by omega,by omega,by decide,f⟩
    exact ⟨10,by omega,by omega,by decide,by omega⟩
  obtain ⟨i,a,c,d,v⟩ := ex
  refine ⟨b+i,by omega,by omega,?_⟩
  unfold Good C
  rw [eq i a c]
  exact Nat.not_prime_of_dvd_of_lt v (by decide) (by omega)

theorem firstExists (he : 2∣n) : ∃ k, First n k := by
  obtain ⟨m,lo,ev,no⟩ := blocker n
  have bad : ∃ j, ¬Good (n+2*j) :=
    ⟨(m-n)/2,by rwa [show n+2*((m-n)/2)=m by omega]⟩
  exact ⟨Nat.find bad,Nat.find_spec bad,
    fun j hj => Classical.byContradiction (fun h => Nat.find_min bad hj h)⟩

theorem rightOdd (hn : 6≤n) (he : 2∣n) : C n % 2=1 ∧ 3≤C n := by
  obtain ⟨a,b,c,d,_⟩ := data hn
  have := a.eq_two_or_odd
  omega

theorem small (hn : 6≤n) (he : 2∣n) (le : C n≤9) : Good n ↔ C n≤7 := by
  obtain ⟨o,s⟩ := rightOdd hn he
  unfold Good
  have z : C n=3 ∨ C n=5 ∨ C n=7 ∨ C n=9 := by omega
  rcases z with h|h|h|h <;> rw [h] <;> decide

theorem nine (hn : 6≤n) (he : 2∣n) (le : C n≤9) (f : First n k) : C (n+2*k)=9 := by
  have bound (j : ℕ) (hj : j≤k) : C (n+2*j)≤9 := by
    induction j with
    | zero => exact le
    | succ j ih =>
      have g := (small (n:=n+2*j) (by omega) (by omega) (ih (by omega))).mp
        (f.2 j (by omega))
      obtain ⟨a,_,c,e,_⟩ := data (n:=n+2*j) (by omega)
      obtain ⟨_,_,_,d,m⟩ := data (n:=n+2*(j+1)) (by omega)
      have := m _ a (by omega)
      omega
  have u := bound k le_rfl
  have v := mt (small (by omega) (by omega) u).mpr f.1
  have := rightOdd (n:=n+2*k) (by omega) (by omega)
  omega

end TM17.Orbit
#print axioms TM17.Orbit.blocker
#print axioms TM17.Orbit.firstExists
#print axioms TM17.Orbit.nine
