import GoldbachRelayPower
import PrismOAI

/-!
# A logarithmic lower bound for squarefree multipliers coprime to t
-/

namespace PrismMass
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open OAI.Ostmann.Supply OAI.Ostmann.Supply.CompletionCounting

open PrimeFamilies EulerBounds

def smooth (n : ℕ) (s : Finset ℕ) :=
  (Icc 1 n).filter (fun k => k.primeFactors ⊆ s)

def unitSet (p : ℕ) : Finset (ZMod p) :=
  if h : p = 0 then ∅ else
    letI : NeZero p := ⟨h⟩
    univ.erase 0

theorem mem {p : ℕ} [NeZero p] (x : ZMod p) : x ∈ unitSet p ↔ x ≠ 0 := by
  simp [unitSet, NeZero.ne p]

theorem local_ratio {p : ℕ} (hp : p.Prime) :
    supportRatio unitSet p = (1:ℝ)/(p-1) := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hc : (unitSet p).card = p-1 := by
    simp [unitSet, hp.ne_zero, card_erase_of_mem, ZMod.card]
  have he : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
  rw [supportRatio,hc,Nat.cast_sub hp.pos,Nat.cast_one]
  field_simp
  ring

theorem ratio_pos (u : ℕ) : 0 < primeProduct (supportRatio unitSet) u := by
  refine prod_pos fun p hp => ?_
  have h := Nat.prime_of_mem_primeFactors hp
  rw [local_ratio h]
  exact div_pos one_pos (sub_pos.mpr (by exact_mod_cast h.one_lt))

theorem price (u : ℕ) (hu : Squarefree u) :
    (u:ℝ) * primeProduct (supportRatio unitSet) u = E u.primeFactors := by
  have ht : (∏ p ∈ u.primeFactors, (p:ℝ)) = u := by
    rw [← Nat.cast_prod (fun p : ℕ => p),Nat.prod_primeFactors_of_squarefree hu]
  unfold primeProduct E
  conv_lhs => lhs;rw [← ht]
  rw [← prod_mul_distrib]
  refine prod_congr rfl fun p hp => ?_
  rw [local_ratio (Nat.prime_of_mem_primeFactors hp),factor,mul_one_div]

theorem density (t : ℕ) (ht : Squarefree t) : (t.totient:ℝ) * E t.primeFactors = t := by
  have he := Nat.totient_mul_prod_primeFactors t
  rw [Nat.prod_primeFactors_of_squarefree ht,mul_comm t.totient] at he
  have hf := Nat.eq_of_mul_eq_mul_left (Nat.pos_of_ne_zero ht.ne_zero) he
  rw [hf,E,Nat.cast_prod,← prod_mul_distrib]
  refine Eq.trans (b:=∏ p ∈ t.primeFactors, (p:ℝ)) (prod_congr rfl ?_)
    (by rw [← Nat.cast_prod (fun p : ℕ => p),Nat.prod_primeFactors_of_squarefree ht])
  intro p hp
  have h := Nat.prime_of_mem_primeFactors hp
  have he : 1 < (p:ℝ) := by exact_mod_cast h.one_lt
  rw [Nat.cast_sub h.pos,Nat.cast_one,factor]
  field_simp

theorem recip_map {S U : Finset ℕ} {d : ℕ} (_hd : 0 < d)
    (h : ∀ k ∈ S, d ∣ k ∧ k/d ∈ U) :
    (∑ k ∈ S, (k:ℝ)⁻¹) ≤ (d:ℝ)⁻¹ * ∑ i ∈ U, (i:ℝ)⁻¹ := by
  rw [mul_sum]
  refine sum_le_sum_of_injOn (fun k => k/d) ?_ (image_subset_iff.mpr fun k hk => (h k hk).2)
    ?_ (fun _ _ _ => by positivity)
  · intro i hi j hj he
    exact (Nat.mul_div_cancel' (h i hi).1).symm.trans
      ((congrArg (d*·) he).trans (Nat.mul_div_cancel' (h j hj).1))
  intro k hk
  rw [← mul_inv,← Nat.cast_mul,Nat.mul_div_cancel' (h k hk).1]

theorem smooth_upper (n : ℕ) {s : Finset ℕ} (hs : good s) :
    ∑ k ∈ smooth n s, (k:ℝ)⁻¹ ≤ E s := by
  induction s using Finset.induction_on with
  | empty =>
    have hi : smooth n ∅ ⊆ {1} := by
      intro i hi
      obtain ⟨hm,hp⟩ := mem_filter.mp hi
      apply mem_singleton.mpr
      by_contra h
      exact notMem_empty _ (hp (Nat.mem_primeFactors.mpr
        ⟨Nat.minFac_prime h,Nat.minFac_dvd i,(Nat.ne_of_gt (mem_Icc.mp hm).1)⟩))
    simpa [E] using (sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (k:ℝ)⁻¹)
      hi (fun _ _ _ => by positivity))
  | @insert p s hps ih =>
    have hp := hs p (mem_insert_self _ _)
    have he : 1 < (p:ℝ) := by exact_mod_cast hp.one_lt
    let U := smooth n (insert p s)
    have ha : (∑ k ∈ U with p ∣ k, (k:ℝ)⁻¹) ≤ (p:ℝ)⁻¹ * ∑ k ∈ U, (k:ℝ)⁻¹ := by
      refine recip_map hp.pos ?_
      intro k hk
      obtain ⟨hu,hd⟩ := mem_filter.mp hk
      obtain ⟨hm,hk⟩ := mem_filter.mp hu
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp hm
      exact ⟨hd,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk₁ hd) hp.pos,
        (Nat.div_le_self k p).trans hk₂⟩,(Nat.primeFactors_mono
          (Nat.div_dvd_of_dvd hd) (Nat.ne_of_gt hk₁)).trans hk⟩⟩
    have hb : U.filter (fun k => ¬p ∣ k) ⊆ smooth n s := by
      intro k hk
      obtain ⟨hu,hd⟩ := mem_filter.mp hk
      obtain ⟨hm,hk⟩ := mem_filter.mp hu
      refine mem_filter.mpr ⟨hm,?_⟩
      intro q hq
      exact (mem_insert.mp (hk hq)).resolve_left (fun h => hd (h ▸ (Nat.mem_primeFactors.mp hq).2.1))
    have hh := (sum_le_sum_of_subset_of_nonneg (f:=fun k : ℕ => (k:ℝ)⁻¹)
      hb (fun _ _ _ => by positivity)).trans (ih (hs.sub (subset_insert _ _)))
    have hw := sum_filter_add_sum_filter_not U (fun k => p ∣ k) (fun k => (k:ℝ)⁻¹)
    change (∑ k ∈ U, (k:ℝ)⁻¹) ≤ _
    rw [E,prod_insert hps,factor,div_mul_eq_mul_div,le_div_iff₀ (by linarith)]
    rw [inv_mul_eq_div,le_div_iff₀ (by linarith)] at ha
    unfold E at hh
    linarith only [ha,mul_le_mul_of_nonneg_right hh (Nat.cast_nonneg (α:=ℝ) p),
      congrArg (fun r : ℝ => r*p) hw]

def rad (n : ℕ) := value n.primeFactors

theorem radical_map {t : ℕ} (ht : t ≠ 0) (Z : ℕ) :
    ∀ n ∈ survivors Z t.primeFactors, rad n ∈ completions Z t := by
  intro n hn
  obtain ⟨hm,he⟩ := mem_filter.mp hn
  have h := good.factors n
  refine mem_filter.mpr ⟨mem_Icc.mpr ⟨h.pos,
    (Nat.le_of_dvd (mem_Icc.mp hm).1 (Nat.prod_primeFactors_dvd n)).trans (mem_Icc.mp hm).2⟩,
    h.sq,?_⟩
  unfold rad value
  apply Nat.Coprime.prod_left
  intro p hp
  have hh := Nat.mem_primeFactors.mp hp
  exact hh.1.coprime_iff_not_dvd.mpr fun hpt =>
    he p (Nat.mem_primeFactors.mpr ⟨hh.1,hpt,ht⟩) hh.2.1

theorem amplify {t : ℕ} (ht : Squarefree t) (Z : ℕ) :
    (t.totient:ℝ) * log ((Z:ℝ)+1) ≤
      (t:ℝ) * ∑ u ∈ completions Z t, primeProduct (supportRatio unitSet) u := by
  have hw : harm Z t.primeFactors ≤
      ∑ u ∈ completions Z t, primeProduct (supportRatio unitSet) u := by
    rw [harm,← sum_fiberwise_of_maps_to (radical_map ht.ne_zero Z)]
    apply sum_le_sum
    intro u hu
    obtain ⟨hi,hf,_⟩ := mem_filter.mp hu
    have hp := (mem_Icc.mp hi).1
    refine le_trans (recip_map (U:=smooth Z u.primeFactors) hp ?_) ?_
    · intro k hk
      obtain ⟨hm,he⟩ := mem_filter.mp hk
      have hd : u ∣ k := he ▸ (show rad k ∣ k from Nat.prod_primeFactors_dvd _)
      obtain ⟨hk₁,hk₂⟩ := mem_Icc.mp (mem_filter.mp hm).1
      refine ⟨hd,mem_filter.mpr ⟨mem_Icc.mpr ⟨Nat.div_pos (Nat.le_of_dvd hk₁ hd) hp,
        (Nat.div_le_self _ _).trans hk₂⟩,?_⟩⟩
      have he' : u.primeFactors = k.primeFactors := by rw [← he,rad,(good.factors k).pf]
      rw [he']
      exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd hd) (Nat.ne_of_gt hk₁)
    have hh := mul_le_mul_of_nonneg_left (smooth_upper Z (good.factors u))
      (by positivity : 0 ≤ (u:ℝ)⁻¹)
    rw [← price u hf,inv_mul_cancel_left₀ (by positivity : (u:ℝ) ≠ 0)] at hh
    exact hh
  have he := (log_add_one_le_harmonic Z).trans (harm_bound Z (good.factors t))
  have hh := mul_le_mul_of_nonneg_left he (Nat.cast_nonneg (α:=ℝ) t.totient)
  rw [← mul_assoc,density t ht,Nat.cast_succ] at hh
  exact hh.trans (mul_le_mul_of_nonneg_left hw (Nat.cast_nonneg _))

end
end PrismMass
