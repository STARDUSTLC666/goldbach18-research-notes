import GoldbachPrismFinal

/-!
# A single exceptional prime set for all squarefree moduli

Select a maximal collection of coprime exceptional moduli. Charge the
logarithm of each selected modulus once, and retain its prime factors.
The remaining moduli can share prime factors arbitrarily.
-/

namespace PrismCover
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open PrismScale PrismLift PrismEvents PrismFinal

def factors (P : Finset ℕ) := P.biUnion Nat.primeFactors
def apart (P : Finset ℕ) := ∀ t ∈ P, ∀ u ∈ P, t ≠ u → t.Coprime u

variable {N R : ℕ} {C : ℝ} {P D A E : Finset ℕ}

theorem pack (S : Finset ℕ) (hs : S ⊆ levels R) :
    ∃ P ⊆ S, apart P ∧ ∀ t ∈ S, 1 < t → ∃ p ∈ factors P, p ∣ t := by
  let W := S.powerset.filter apart
  have h₀ : ∅ ∈ W := mem_filter.mpr ⟨mem_powerset.mpr (empty_subset _),by simp [apart]⟩
  obtain ⟨J,hj,hmax⟩ := exists_max_image W Finset.card ⟨∅,h₀⟩
  obtain ⟨hh,hc⟩ := mem_filter.mp hj
  have hJ := mem_powerset.mp hh
  refine ⟨J,hJ,hc,?_⟩
  intro t ht hlarge
  by_contra! h
  have ha (u : ℕ) (hu : u ∈ J) : t.Coprime u := by
    by_contra hn
    obtain ⟨p,hp,hd,he⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
    have hpos := (mem_filter.mp (hs (hJ hu))).2.ne_zero
    exact h p (mem_biUnion.mpr ⟨u,hu,Nat.mem_primeFactors.mpr ⟨hp,he,hpos⟩⟩) hd
  have hn : t ∉ J := by
    intro hm
    have he := (ha t hm).gcd_eq_one
    rw [Nat.gcd_self] at he
    omega
  have hi : insert t J ∈ W := by
    refine mem_filter.mpr ⟨mem_powerset.mpr (insert_subset ht hJ),?_⟩
    intro u hu v hv hne
    rcases mem_insert.mp hu with rfl|huJ
    · rcases mem_insert.mp hv with h'|hv
      · exact (hne h'.symm).elim
      exact ha _ hv
    rcases mem_insert.mp hv with rfl|hvJ
    · exact (ha _ huJ).symm
    exact hc _ huJ _ hvJ hne
  have hx := hmax _ hi
  rw [card_insert_of_notMem hn] at hx
  omega

theorem range (hs : P ⊆ levels R) : factors P ⊆ R.primesLE := by
  intro p hp
  obtain ⟨t,ht,hp⟩ := mem_biUnion.mp hp
  obtain ⟨h₁,h₂⟩ := mem_Icc.mp (mem_filter.mp (hs ht)).1
  obtain ⟨hpr,hd,_⟩ := Nat.mem_primeFactors.mp hp
  exact Nat.mem_primesLE.mpr ⟨(Nat.le_of_dvd h₁ hd).trans h₂,hpr⟩

theorem weight (hs : P ⊆ levels R) (hc : apart P) (hr : (R:ℝ) ≤ N) :
    ∑ p ∈ factors P, log p ≤ (P.card:ℝ)*log N := by
  have hd : (P : Set ℕ).PairwiseDisjoint Nat.primeFactors := by
    intro t ht u hu hne
    refine Finset.disjoint_left.mpr fun p hp hq => ?_
    obtain ⟨hpr,hpt,_⟩ := Nat.mem_primeFactors.mp hp
    exact Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨p,hpr,hpt,(Nat.mem_primeFactors.mp hq).2.1⟩ (hc t ht u hu hne)
  rw [factors,sum_biUnion hd,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun t ht => ?_
  obtain ⟨hh,hf⟩ := mem_filter.mp (hs ht)
  have he : (∑ p ∈ t.primeFactors, log p) = log t := by
    have hp : ∀ p ∈ t.primeFactors, (p:ℝ) ≠ 0 :=
      fun _ h => Nat.cast_ne_zero.mpr (Nat.mem_primeFactors.mp h).1.ne_zero
    rw [← Real.log_prod hp,← Nat.cast_prod,Nat.prod_primeFactors_of_squarefree hf]
  rw [he]
  exact Real.log_le_log (Nat.cast_pos.mpr (mem_Icc.mp hh).1)
    ((Nat.cast_le.mpr (mem_Icc.mp hh).2).trans hr)

theorem size (h : Ready C N) (he : E ⊆ R.primesLE) :
    (E.card:ℝ) ≤ log N + (∑ p ∈ E, log p)/log (log N) := by
  let A := E.filter fun p : ℕ => (p:ℝ) ≤ log N
  let B := E.filter fun p : ℕ => ¬ (p:ℝ) ≤ log N
  have ha : A ⊆ Ioc (0:ℕ) ⌊log N⌋₊ := by
    intro p hp
    obtain ⟨hm,hp⟩ := mem_filter.mp hp
    exact mem_Ioc.mpr ⟨(Nat.mem_primesLE.mp (he hm)).2.pos,Nat.le_floor hp⟩
  have hA : (A.card:ℝ) ≤ log N := by
    have hv := card_le_card ha
    rw [Nat.card_Ioc,Nat.sub_zero] at hv
    exact (Nat.cast_le.mpr hv).trans (Nat.floor_le (zero_le_one.trans h.log1))
  have hB : (B.card:ℝ)*log (log N) ≤ ∑ p ∈ E, log p := by
    rw [← nsmul_eq_mul,← sum_const]
    exact (sum_le_sum (s:=B) (g:=fun p : ℕ => log p) fun _ hp =>
      Real.log_le_log (zero_lt_one.trans_le h.log1)
        (le_of_not_ge (mem_filter.mp hp).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun p _ _ => log_natCast_nonneg p))
  have hcard : A.card + B.card = E.card := card_filter_add_card_filter_not (s:=E) (fun p : ℕ => (p:ℝ) ≤ log N)
  rw [← hcard,Nat.cast_add]
  exact add_le_add hA ((le_div_iff₀ (zero_lt_one.trans_le h.twice)).mpr hB)

theorem common (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, ∀ D A, Shape N D A → Tests C N D A → scale N ≤ D.card →
      ∃ E ⊆ (horizon N).primesLE,
        (∑ p ∈ E, log p) ≤ PrismFinal.constant C * log N^4 / log (log N) ∧
        (E.card:ℝ) ≤ log N + PrismFinal.constant C * log N^4 / log (log N)^2 ∧
        ∀ t ∈ levels (horizon N), 1 < t → (∀ p ∈ E, ¬ p ∣ t) →
        ∀ B ⊆ units t, |delta D t B| < 2*((D.card:ℝ)/log N) ∧
          |delta A t B| < 2*((D.card:ℝ)/log N) := by
  filter_upwards [PrismFinal.count hc,PrismScale.ready hc] with N hcount h
  intro D A hs ht hk
  let T := levels (horizon N)
  let S := outliers N D A T
  have hS : S ⊆ T := filter_subset _ _
  obtain ⟨P,hP,hcP,hcover⟩ := pack S hS
  have hp := hP.trans hS
  have he : outliers N D A P = P := by
    exact filter_eq_self.mpr fun _ ht => (mem_filter.mp (hP ht)).2
  have hh := hcount _ _ hs ht hk P hp hcP
  rw [he] at hh
  have hr : (horizon N:ℝ) ≤ N :=
    ((Nat.cast_le.mpr (PrismReturn.reach h)).trans h.tests).trans
      (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast h.nat)))
  have hw : ∑ p ∈ factors P, log p ≤ PrismFinal.constant C * log N^4 / log (log N) := by
    refine (weight hp hcP hr).trans ((mul_le_mul_of_nonneg_right hh (log_natCast_nonneg N)).trans_eq ?_)
    ring
  have hE := range hp
  refine ⟨factors P,hE,hw,(size h hE).trans (add_le_add le_rfl ?_),?_⟩
  · exact (div_le_div_of_nonneg_right hw (zero_le_one.trans h.twice)).trans_eq
      (by simp only [div_eq_mul_inv, mul_inv_rev, sq]; ring)
  intro t htm hlo havoid B hb
  have hgood : t ∉ S := by
    intro hm
    obtain ⟨p,hp',hd⟩ := hcover _ hm hlo
    exact havoid p hp' hd
  constructor
  · exact lt_of_not_ge fun hx => hgood (mem_filter.mpr ⟨htm,Or.inl ⟨B,hb,hx⟩⟩)
  exact lt_of_not_ge fun hx => hgood (mem_filter.mpr ⟨htm,Or.inr ⟨B,hb,hx⟩⟩)

end
end PrismCover
