import SeedCombo57
/-! A common prime divisor of all repeat distances is the only obstacle
to finding an additive progression of coprime residue within this semigroup. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

def Common (R : Repeats) (d : ℕ) := ∀ i j, R i j → d ∣ (j-i).toNat

def Guard (R : Repeats) (a : ℕ) := ∃ d : ℕ, d.Prime ∧ d ∣ a ∧ Common R d

variable {R : Repeats}

lemma vary (no : ¬ Guard R a) (prime : d.Prime) (old : Combo R u)
    (bad : d ∣ a+u) : ∃ g, Combo R g ∧ ¬ d ∣ g := by
  by_cases du : d ∣ u
  · have da := (Nat.dvd_add_left du).mp bad
    have miss : ¬ Common R d := fun e => no ⟨d,prime,da,e⟩
    unfold Common at miss
    push Not at miss
    obtain ⟨i,j,m,h⟩ := miss
    exact ⟨_,.single m,h⟩
  exact ⟨_,old,du⟩

theorem simultaneous (no : ¬ Guard R a) (S : Finset ℕ) (pr : ∀ d ∈ S, Nat.Prime d) :
    ∃ u, Combo R u ∧ ∀ d ∈ S, ¬ d ∣ a+u := by
  induction S using Finset.induction_on with
  | empty => exact ⟨0,.zero,by simp⟩
  | @insert d S out ih =>
    have pd := pr d (mem_insert_self _ _)
    have ps (e : ℕ) (he : e ∈ S) := pr e (mem_insert_of_mem he)
    obtain ⟨u,m,ok⟩ := ih ps
    by_cases test : d ∣ a+u
    · obtain ⟨g,l,avoid⟩ := vary no pd m test
      let P := ∏ e ∈ S, e
      have cp : d.Coprime P := by
        apply Nat.coprime_prod_right_iff.mpr
        intro e he
        apply pd.coprime_iff_not_dvd.mpr
        intro dvd
        rcases (Nat.dvd_prime (ps e he)).mp dvd with eq|eq
        · have := pd.two_le
          omega
        exact out (eq.symm ▸ he)
      refine ⟨u+g*P,m.add (l.mul P),?_⟩
      intro e he
      rw [←Nat.add_assoc]
      rcases mem_insert.mp he with rfl|he
      · rw [Nat.dvd_add_right test]
        exact pd.coprime_iff_not_dvd.mp
          ((pd.coprime_iff_not_dvd.mpr avoid).mul_right cp)
      have div : e ∣ P := dvd_prod_of_mem _ he
      rw [Nat.dvd_add_left (dvd_mul_of_dvd_right div g)]
      exact ok e he
    refine ⟨u,m,?_⟩
    intro e he
    rcases mem_insert.mp he with rfl|he
    · exact test
    exact ok e he

theorem coprime_combo (no : ¬ Guard R a) (ha : 2 ≤ a)
    (lt : ∀ i j, R i j → i < j) :
    ∃ u d, Combo R u ∧ Combo R d ∧ 0 < d ∧ (a+u).Coprime d := by
  have some_pair : ∃ i j, R i j := by
    by_contra! e
    exact no ⟨a.minFac,Nat.minFac_prime (by omega),Nat.minFac_dvd a,
      fun i j h => (e i j h).elim⟩
  obtain ⟨i,j,e⟩ := some_pair
  let d := (j-i).toNat
  have pos : 0 < d := by have := lt i j e; unfold d; omega
  obtain ⟨u,m,ok⟩ := simultaneous no d.primeFactors
    (fun _ p => (Nat.mem_primeFactors.mp p).1)
  exact ⟨u,d,m,.single e,pos,Nat.coprime_of_dvd
    (fun f pf l r => ok f (Nat.mem_primeFactors.mpr ⟨pf,r,pos.ne'⟩) l)⟩

theorem pump_prime (no : ¬ Guard R a) (ha : 2 ≤ a)
    (lt : ∀ i j, R i j → i < j) :
    ∃ u, Combo R u ∧ (a+u).Prime := by
  obtain ⟨u,d,m,l,pos,cp⟩ := coprime_combo no ha lt
  obtain ⟨j,prime,_⟩ := progression pos cp 0
  exact ⟨u+d*j,m.add (l.mul j),by rwa [←Nat.add_assoc]⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.coprime_combo
#print axioms Goldbach18.Seed57.pump_prime

