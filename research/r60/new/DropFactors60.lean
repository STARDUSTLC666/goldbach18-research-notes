import DropTriple60
/-! Every descent with an unmodified window spends at least one
prime divisor from a single set for the whole transition table. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset Powers58
variable {k c p q a : ℕ} {M : Machine k} {o z : Fin k}

noncomputable def primesOf (M : Machine k) := (strides M).biUnion Nat.primeFactors

lemma sum_prod (S : Finset ℕ) (big : ∀ n ∈ S, 2 ≤ n) : cost S ≤ ∏ n ∈ S, n := by
  induction S using Finset.induction_on with
  | empty => simp [cost]
  | @insert a S out ih =>
    have ha := big a (mem_insert_self _ _)
    have hb (n) (h : n ∈ S) := big n (mem_insert_of_mem h)
    rw [cost,sum_insert out,prod_insert out]
    rcases S.eq_empty_or_nonempty with h|⟨x,h⟩
    · simp [h]
    have lo : 2 ≤ cost S := (hb x h).trans
      (single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) h)
    apply le_trans _ (Nat.mul_le_mul_left a (ih hb))
    change a + cost S ≤ a * cost S
    nlinarith [Nat.mul_le_mul ha lo, Nat.zero_le ((a-2)*(cost S-2))]

lemma primeSum (n : ℕ) : cost n.primeFactors ≤ n := by
  by_cases e : n=0
  · simp [e,cost]
  exact (sum_prod _ (fun _ h => (Nat.mem_primeFactors.mp h).1.two_le)).trans
    (Nat.le_of_dvd (Nat.pos_of_ne_zero e) (Nat.prod_primeFactors_dvd _))

theorem factorCost (S : Finset ℕ) : cost (S.biUnion Nat.primeFactors) ≤ cost S := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a S h ih =>
    have u := sum_union_inter (s₁:=a.primeFactors) (s₂:=S.biUnion Nat.primeFactors)
      (f:=fun n => n)
    rw [biUnion_insert,cost,cost,sum_insert h]
    exact (Nat.le_add_right _ _).trans (u.le.trans (Nat.add_le_add (primeSum a) ih))

theorem excused (room : Room M c) (size : 2 ≤ c) (v : Valid M o z) (hq : 2 ≤ q)
    (dry : ¬ Mark M o q c) : ∃ p ∈ primesOf M, p ∣ q := by
  by_contra! bad
  let D := ∏ d ∈ strides M, d
  have ok : Compatible M D := fun _ hd => dvd_prod_of_mem (fun i => i) hd
  have pos : 0 < D := prod_pos fun _ hd => Nat.lt_trans Nat.zero_lt_one (belongs.mp hd).1
  apply dry (need room size ok pos v hq _)
  apply Nat.coprime_prod_right_iff.mpr
  intro d hd
  apply Nat.coprime_of_dvd
  intro p hp divq divd
  have := (belongs.mp hd).1
  exact bad p (mem_biUnion.mpr ⟨d,hd,Nat.mem_primeFactors.mpr ⟨hp,divd,by omega⟩⟩) divq

theorem spend (room : Room M c) (size : 2 ≤ c) (v : Valid M o z)
    (hp : p.Prime) (hq : 2 ≤ p^a) (dry : ¬ Mark M o (p^a) c) : p ∈ primesOf M := by
  obtain ⟨d,hd,e⟩ := excused room size v hq dry
  obtain ⟨b,_,u⟩ := mem_biUnion.mp hd
  have prime := (Nat.mem_primeFactors.mp u).1
  have same := ((Nat.dvd_prime hp).mp (prime.dvd_of_dvd_pow e)).resolve_left prime.ne_one
  exact same ▸ hd

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.factorCost
#print axioms Goldbach18.Drop60.excused
#print axioms Goldbach18.Drop60.spend
