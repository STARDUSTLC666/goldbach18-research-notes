import GoldbachCommonSet

/-!
# A bound on the full population of any cell with a retained witness

The witness lies in one fixed set, independently of q and W. The points
counted in its cell need not be retained.
-/

namespace CommonAtoms
open Filter Finset Real PrimeFamilies ProfileDivisors DivisorMoments
  PeriodicSieve CharacterTransfer SemiprimeReduction SwapAveraging LocalSieve LocalMobius ProfileTransfer LocalTransfer CommonErrors PatternLaw MaskAverage PatternAtoms ClassCapacity MaskCapacity CommonSet
open scoped Classical
noncomputable section

def factor (C : ℝ) := 64 * CommonRows.constant C
def budget (C : ℝ) (N : ℕ) := factor C * CleanRows.volume N

theorem positive {C : ℝ} (hc : 0 ≤ C) : 0 < factor C :=
  mul_pos (by norm_num) (CommonRows.positive hc)

theorem nonneg {C : ℝ} {N : ℕ} (hc : 0 ≤ C) (hl : 1 ≤ log N) :
    0 ≤ budget C N := mul_nonneg (positive hc).le
      (mul_nonneg (base_nonneg hl) (log_natCast_nonneg N))

theorem embed {N q n : ℕ} {W S : Finset ℕ} (hw : legal N q W)
    (hn : n ∈ S) (hlt : ∀ a ∈ S, a < N) :
    let v := sample N q W n
    PatternAtoms.fiber N q W v S ⊆ row N (q * value v.2) n (W \ v.2) S := by
  intro v
  have hv : n ∈ PatternAtoms.fiber N q W v S := mem_filter.mpr ⟨hn,rfl⟩
  have hmem (a : ℕ) (ha : a ∈ PatternAtoms.fiber N q W v S) :
      a < N ∧ sample N q W a = v :=
    ⟨hlt _ (mem_filter.mp ha).1,(mem_filter.mp ha).2⟩
  have hprod (a : ℕ) (ha : a ∈ PatternAtoms.fiber N q W v S) : value v.2 ∣ N-a := by
    rw [← (hmem _ ha).2]
    exact PatternLaw.prod_dvd (hmem _ ha).1 (good_of hw)
  intro a ha
  have h : a ≡ n [MOD q] := congrArg Prod.fst (hmem _ ha).2
  have h' : a ≡ n [MOD value v.2] := ((Nat.modEq_iff_dvd' (hlt a (mem_filter.mp ha).1).le).mpr
    (hprod a ha)).trans ((Nat.modEq_iff_dvd' (hlt n hn).le).mpr (hprod n hv)).symm
  have he : a ≡ n [MOD q*value v.2] := by
    rw [← (prod_coprime hw (show v.2 ⊆ W from filter_subset _ _)).lcm_eq_mul]
    exact Nat.modEq_and_modEq_iff_modEq_lcm.mp ⟨h,h'⟩
  refine mem_filter.mpr ⟨mem_filter.mpr ⟨(mem_filter.mp ha).1,he⟩,?_⟩
  intro p hp hd
  obtain ⟨hp₁,hp₂⟩ := Finset.mem_sdiff.mp hp
  apply hp₂
  rw [← (hmem _ ha).2]
  exact mem_filter.mpr ⟨hp₁,hd⟩

theorem witness {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ D A : Finset ℕ, Shape N D A → Tests C N D A →
    ∀ n ∈ keep C N D A, ∀ q : ℕ, usable N q → ∀ W : Finset ℕ, legal N q W →
      let v := sample N q W n
      v ∈ space q W ∧ ((PatternAtoms.fiber N q W v (D ∪ A)).card:ℝ) ≤ budget C N * atom q W v := by
  filter_upwards [CommonRows.progression hc,PatternCost.estimate hc,ProfileSquares.asymptotics,
    properties hc,LocalSieve.short] with N hr hh hn hv hshort
  intro he D A hs ht n hn' q hq W hw
  obtain ⟨hlt,hgood,hτ,hv'⟩ := hv D A hs q hq W n hn'
  let v := sample N q W n
  have hs' := mem_powerset.mp (mem_product.mp hv').2
  have hg := (good_of hw).sub hs'
  have hq' := hq.1
  have hdiv : value v.2 ∣ N-n := PatternLaw.prod_dvd hlt (good_of hw)
  have h₁ : value v.2 ≤ level N :=
    hshort W hw.1 _ (Nat.sub_pos_of_lt hlt)
      (hτ.trans (pow_le_pow_right₀ hn.2.1 (by decide))) _ (value_dvd hs') hdiv
  have hm : q * value v.2 ≤ level N ^ 2 := (Nat.mul_le_mul hq.2.1 h₁).trans_eq (sq _).symm
  have hτ' : tau (q * value v.2) ≤ (log N)^22 := by
    refine (submult _ _).trans ?_
    rw [show 22 = 16+6 by decide,pow_add]
    exact mul_le_mul hq.2.2 ((tau_mono (Nat.sub_pos_of_lt hlt) hdiv).trans hτ)
      (tau_pos _) (pow_nonneg (log_natCast_nonneg N) _)
  have hd (p : ℕ) (h' : p ∈ W \ v.2) : ¬p ∣ q * value v.2 := by
    obtain ⟨h₀,hnot⟩ := Finset.mem_sdiff.mp h'
    intro he'
    have hpd := ((good_of hw p h₀).dvd_mul.mp he').resolve_left (hw.2 _ h₀).2
    have hf := Nat.mem_primeFactors.mpr ⟨good_of hw p h₀,hpd,hg.pos.ne'⟩
    rw [hg.pf] at hf
    exact hnot hf
  have hrow := hr he D A hs ht _ (Nat.mul_pos hq' hg.pos) hm hτ' n hlt hgood (W \ v.2)
    (sdiff_subset.trans hw.1) (fun _ h' => (hw.2 _ (Finset.mem_sdiff.mp h').1).1) hd
  have hb := hrow.trans (mul_le_mul_of_nonneg_left (hh he q hq' W hw _ hs')
    (mul_nonneg (CommonRows.positive hc).le (base_nonneg hn.2.1)))
  have hφ := unit_pos (Nat.mul_pos hq' hg.pos)
  have hem := embed hw (Finset.mem_sdiff.mp hn').1 (fun _ h => SwapMoment.below hs h)
  refine ⟨hv',(Nat.cast_le.mpr (card_le_card hem)).trans ?_⟩
  refine le_trans ((le_div_iff₀ hφ).mpr ((mul_comm _ _).le.trans hb)) ?_
  rw [Nat.totient_mul (prod_coprime hw hs'),Nat.cast_mul,atom,pattern,hit_eq hg,budget,
    factor,CleanRows.volume]
  exact le_of_eq (by ring)

end
end CommonAtoms
