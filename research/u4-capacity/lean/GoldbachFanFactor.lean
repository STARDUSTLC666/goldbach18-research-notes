import GoldbachFanStock

/-!
# One possible lost prime for the entire set at each modulus
-/

namespace FanFactor
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanPool SignalLift

def Principal (C : ℝ) (N : ℕ) (D A : Finset ℕ) : Prop :=
  ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sqrt N → gap q A D ≤ tolerance C N

variable {C a : ℝ} {N q : ℕ} {D A : Finset ℕ}

theorem Principal.pass (ht : Principal C N D A) : Pass C N D A :=
  fun p hp => ht p hp.pos

theorem identity_sum (q : ℕ) (S : Finset ℕ) :
    test (1 : DirichletCharacter ℂ q) S = (S.card:ℂ) - ((losses q S).card:ℂ) := by
  have h (n : ℕ) : (1 : DirichletCharacter ℂ q) (n : ZMod q) =
      (1:ℂ) - (if ¬ n.Coprime q then 1 else 0) := by
    by_cases h : ¬n.Coprime q
    · have h' := mt (ZMod.isUnit_iff_coprime n q).mp h
      rw [MulChar.map_nonunit _ h',ite_eq_left h,sub_self]
    · rw [MulChar.one_apply ((ZMod.isUnit_iff_coprime n q).mpr (not_not.mp h)),
        ite_eq_right h,sub_zero]
  unfold test losses
  simp only [h,Finset.sum_sub_distrib,Finset.sum_boole,Finset.sum_const,nsmul_eq_mul,mul_one]

theorem gap_formula (q : ℕ) {A D : Finset ℕ} (he : D.card = A.card) :
    gap q A D = |((losses q D).card:ℝ) - ((losses q A).card:ℝ)| := by
  unfold gap
  rw [identity_sum,identity_sum,he]
  have eq : (A.card:ℂ) - ((losses q A).card:ℂ) -
      ((A.card:ℂ) - ((losses q D).card:ℂ)) =
      ((((losses q D).card:ℝ) - ((losses q A).card:ℝ):ℝ):ℂ) := by push_cast; ring
  rw [eq,Complex.norm_real,Real.norm_eq_abs]

theorem losses_prime {q : ℕ} (hq : 0 < q) {D : Finset ℕ} (hd : ∀ d ∈ D, d.Prime) :
    (losses q D).card ≤ q := by
  have hsub : losses q D ⊆ Icc 1 q := by
    intro n hn
    obtain ⟨he,h⟩ := mem_filter.mp hn
    have hp := hd n he
    have hdiv : n ∣ q := of_not_not (mt hp.coprime_iff_not_dvd.mpr h)
    exact mem_Icc.mpr ⟨hp.pos,Nat.le_of_dvd hq hdiv⟩
  simpa using card_le_card hsub

theorem divisor {n p : ℕ} (ha : n ∈ pool a N) (hp : p.Prime) (hd : p ∣ n) :
    low a N < p ∧ n/p ∈ primes (high a N) := by
  obtain ⟨_,_,_,i,j,hi,hj,hl,he,hu,hv⟩ := props ha
  have ht : (i:ℝ) ≤ j := by exact_mod_cast hl
  have hz : 0 ≤ high a N := (Nat.cast_nonneg j).trans hv.le
  rw [← he] at hd ⊢
  rcases hp.dvd_mul.mp hd with hd|hd
  · rw [(Nat.prime_dvd_prime_iff_eq hp hi).mp hd,Nat.mul_div_cancel_left _ hi.pos]
    exact ⟨hu,(mem_primes hz).mpr ⟨hv.le,hj⟩⟩
  · rw [(Nat.prime_dvd_prime_iff_eq hp hj).mp hd,Nat.mul_div_cancel _ hj.pos]
    exact ⟨hu.trans_le ht,(mem_primes hz).mpr ⟨ht.trans hv.le,hi⟩⟩

theorem common (ha : A ⊆ pool a N) {n : ℕ} (h : n ∈ losses q A) :
    ∃ p : ℕ, p.Prime ∧ p ∣ n ∧ p ∣ q ∧ low a N < p := by
  obtain ⟨hn,he⟩ := mem_filter.mp h
  obtain ⟨p,hp,h₁,h₂⟩ := Nat.Prime.not_coprime_iff_dvd.mp he
  exact ⟨p,hp,h₁,h₂,(divisor (ha hn) hp h₁).1⟩

theorem count (ha : A ⊆ pool a N) (hy : 0 < low a N)
    (hq : 0 < q) (hb : (q:ℝ) ≤ (low a N)^2) :
    (losses q A).card ≤ (primes (high a N)).card := by
  rcases (losses q A).eq_empty_or_nonempty with hz|⟨x,hx⟩
  · rw [hz,card_empty]; exact Nat.zero_le _
  obtain ⟨p,hp,_,hdiv,hlo⟩ := common ha hx
  have all (n : ℕ) (h : n ∈ losses q A) : p ∣ n := by
    obtain ⟨r,hpr,hn,hrq,hle⟩ := common ha h
    by_cases hne : p = r
    · rwa [hne]
    have hd := ((Nat.coprime_primes hp hpr).mpr hne).mul_dvd_of_dvd_of_dvd hdiv hrq
    have hmul : (p:ℝ) * r ≤ q := by exact_mod_cast Nat.le_of_dvd hq hd
    nlinarith [mul_lt_mul_of_pos_right hlo (hy.trans hle),mul_lt_mul_of_pos_left hle hy]
  apply card_le_card_of_injOn (fun n => n/p)
  · exact fun n hn => (divisor (ha (mem_filter.mp hn).1) hp (all n hn)).2
  · intro n hn m hm e
    change n/p = m/p at e
    exact (Nat.mul_div_cancel' (all n hn)).symm.trans
      ((congrArg (p*·) e).trans (Nat.mul_div_cancel' (all m hm)))

end
end FanFactor
