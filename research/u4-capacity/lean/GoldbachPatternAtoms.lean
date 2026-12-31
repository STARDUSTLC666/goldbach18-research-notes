import GoldbachPatternCost

/-!
# A uniform estimate for each reduced residue and each exact hit pattern
-/

namespace PatternAtoms
open Filter Finset Real PatternLaw PrimeFamilies ProfileDivisors ClassCapacity
  ProfileTransfer MaskAverage MaskCapacity CleanRows OffsetSieve
open scoped Classical
noncomputable section

def shortSet (C : ℝ) (N : ℕ) (A : Finset ℕ) :=
  (balanced C N A).filter fun a => part N (N-a) ≤ level N

def fiber (N q : ℕ) (W : Finset ℕ) (v : Label) (S : Finset ℕ) :=
  S.filter fun n => sample N q W n = v

theorem unit {C : ℝ} {N a q : ℕ} {A : Finset ℕ}
    (hr : (level N:ℝ) ≤ SemiprimeReduction.lower (C+1) N)
    (ha : a ∈ balanced C N A) (hq : 1 ≤ q) (hQ : q ≤ level N) :
    q.Coprime (a % q) := by
  have hc : q.Coprime a := by
    by_contra h
    obtain ⟨p,hp,hd,hd'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
    exact ClassProfile.avoids hr ha hp ((Nat.le_of_dvd hq hd).trans hQ) hd'
  change q.gcd (a % q) = 1
  rw [Nat.gcd_comm,← Nat.gcd_rec]
  exact hc

theorem inside {C : ℝ} {N a q : ℕ} {A : Finset ℕ}
    (hr : (level N:ℝ) ≤ SemiprimeReduction.lower (C+1) N)
    (ha : a ∈ balanced C N A) (hq : 1 ≤ q) (hQ : q ≤ level N) (W : Finset ℕ) :
    sample N q W a ∈ space q W :=
  mem_product.mpr ⟨mem_filter.mpr ⟨mem_range.mpr (Nat.mod_lt _ hq),unit hr ha hq hQ⟩,
    mem_powerset.mpr (filter_subset _ _)⟩

theorem short {N q a : ℕ} {C : ℝ} {W A : Finset ℕ} (hw : legal N q W)
    (ha : a ∈ shortSet C N A) (hlt : a < N) :
    value (hits N W a) ≤ level N := by
  have hg := (good_of hw).sub (show hits N W a ⊆ W from filter_subset _ _)
  have hs : (value (hits N W a)).primeFactors ⊆ (small N).primesLE := by
    rw [hg.pf]
    exact (filter_subset _ _).trans hw.1
  have hd := (detects (Nat.sub_pos_of_lt hlt) (Nat.sub_le _ _) hs).mpr (prod_dvd hlt (good_of hw))
  exact (Nat.le_of_dvd (part_pos N (Nat.sub_pos_of_lt hlt)) hd).trans (mem_filter.mp ha).2

theorem common {N q : ℕ} {W V : Finset ℕ} {v : Label}
    (hw : legal N q W) (hv : v ∈ space q W)
    (hs : V.Nonempty) (h : ∀ n ∈ V, n < N ∧ sample N q W n = v) :
    ∃ U : ℕ, N ≤ U ∧ ∀ n ∈ V, q * value v.2 ∣ U-n ∧ ∀ p ∈ W \ v.2, ¬p ∣ N-n := by
  obtain ⟨a,ha⟩ := hs
  have hh := mem_powerset.mp (mem_product.mp hv).2
  have hg := (good_of hw).sub hh
  let U := a + N * (q * value v.2)
  have hq : 0 < q := Nat.zero_lt_of_lt (mem_range.mp (mem_filter.mp (mem_product.mp hv).1).1)
  have hu : N ≤ U := (Nat.le_mul_of_pos_right N (Nat.mul_pos hq hg.pos)).trans (Nat.le_add_left _ _)
  have haU : a ≡ U [MOD q * value v.2] :=
    (Nat.modEq_iff_dvd' (Nat.le_add_right _ _)).mpr (by rw [Nat.add_sub_cancel_left]; exact dvd_mul_left _ _)
  have hit_all (n : ℕ) (hn : n ∈ V) : value v.2 ∣ N-n := by
    rw [← (h n hn).2]
    exact prod_dvd (h n hn).1 (good_of hw)
  refine ⟨U,hu,fun n hn => ⟨(prod_coprime hw hh).mul_dvd_of_dvd_of_dvd ?_ ?_,?_⟩⟩
  · have hna : n ≡ a [MOD q] := congrArg Prod.fst ((h n hn).2.trans (h a ha).2.symm)
    exact (Nat.modEq_iff_dvd' ((h n hn).1.le.trans hu)).mp
      (hna.trans (haU.of_dvd (dvd_mul_right _ _)))
  · have hna : n ≡ a [MOD value v.2] := ((Nat.modEq_iff_dvd' (h n hn).1.le).mpr
      (hit_all n hn)).trans ((Nat.modEq_iff_dvd' (h a ha).1.le).mpr (hit_all a ha)).symm
    exact (Nat.modEq_iff_dvd' ((h n hn).1.le.trans hu)).mp
      (hna.trans (haU.of_dvd (dvd_mul_left _ _)))
  · intro p hp hd
    obtain ⟨hp₁,hp₂⟩ := Finset.mem_sdiff.mp hp
    apply hp₂
    rw [← (h n hn).2]
    exact mem_filter.mpr ⟨hp₁,hd⟩

theorem bound {C : ℝ} (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ q : ℕ, 1 ≤ q → q ≤ level N →
      ∀ W : Finset ℕ, legal N q W → ∀ A : Finset ℕ, (∀ a ∈ A, a < N) →
      ∀ v ∈ space q W, ((fiber N q W v (shortSet C N A)).card:ℝ) ≤
        64 * coeff C * volume N * atom q W v := by
  filter_upwards [OffsetSieve.progression hc,PatternCost.estimate hc,ProfileSquares.asymptotics]
    with N hr hh hn
  intro he q hq hQ W hw A ha v hv
  let V := fiber N q W v (shortSet C N A)
  have hc' := coeff_pos hc
  have hp := SwapMoment.volume_pos hn.1 hn.2.1 hn.2.2.1
  have hu := atom_pos he hq hw hv
  rcases V.eq_empty_or_nonempty with hn'|hne
  · change (V.card:ℝ) ≤ _
    rw [hn',card_empty,Nat.cast_zero]
    positivity
  have hs : V ⊆ balanced C N A := (filter_subset _ _).trans (filter_subset _ _)
  have hmem (n : ℕ) (h : n ∈ V) : n < N ∧ sample N q W n = v :=
    ⟨ha _ (SemiprimeReduction.mem_core.mp (hs h)).1,(mem_filter.mp h).2⟩
  obtain ⟨U,hU,h⟩ := common hw hv hne hmem
  have hs' := mem_powerset.mp (mem_product.mp hv).2
  have hg := (good_of hw).sub hs'
  have h₁ : value v.2 ≤ level N := by
    obtain ⟨a,h₀⟩ := hne
    rw [← (hmem _ h₀).2]
    exact short hw (mem_filter.mp h₀).1 (hmem _ h₀).1
  have hm : q * value v.2 ≤ level N ^ 2 := (Nat.mul_le_mul hQ h₁).trans_eq (sq _).symm
  have hd (p : ℕ) (h' : p ∈ W \ v.2) : ¬p ∣ q * value v.2 := by
    obtain ⟨h₀,hnot⟩ := Finset.mem_sdiff.mp h'
    intro he'
    have hdiv := ((good_of hw p h₀).dvd_mul.mp he').resolve_left (hw.2 _ h₀).2
    have hf := Nat.mem_primeFactors.mpr ⟨good_of hw p h₀,hdiv,hg.pos.ne'⟩
    rw [hg.pf] at hf
    exact hnot hf
  have hrow := hr he U hU _ (Nat.mul_pos hq hg.pos) hm (W \ v.2)
    (fun _ h' => (hw.2 _ (Finset.mem_sdiff.mp h').1).1) hd A ha V hs h
  have hb := hrow.trans (mul_le_mul_of_nonneg_left (hh he q hq W hw _ hs')
    (mul_nonneg hc'.le (base_nonneg hn.2.1)))
  have hφ := unit_pos (Nat.mul_pos hq hg.pos)
  refine le_trans ((le_div_iff₀ hφ).mpr ((mul_comm _ _).le.trans hb)) ?_
  rw [Nat.totient_mul (prod_coprime hw hs'),Nat.cast_mul,atom,pattern,hit_eq hg,volume]
  exact le_of_eq (by ring)

end
end PatternAtoms
