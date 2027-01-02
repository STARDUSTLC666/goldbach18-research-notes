import GoldbachAnchorResidual

/-!
# The whole deep region can be restored in arbitrary orientations
-/

namespace AnchorMerge
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine AnchorDepth AnchorScale AnchorResidual CensusScale CensusRows CensusScreen CensusWeighted WholeEnergy PrimeBand

variable {C : ℝ} {N q p t x : ℕ} {A B : Finset ℕ}

theorem least (hx : deep C N x) (hp : p.Prime) (hd : p ∣ x) :
    cut C N < p := hx.2.2.trans_le (Nat.cast_le.mpr (Nat.minFac_le_of_dvd hp.two_le hd))

theorem multi (hc : 0 ≤ C) (h : Ready C N)
    (hz : 0 < cut C N) (hp : p.Prime) (hl : cut C N < p) (hu : (p:ℝ) ≤ sqrt N)
    (hs : A ⊆ columns N) (ht : ∀ n ∈ A, tidy N n) :
    (mult A p).card ≤ (primes (N / cut C N)).card := by
  apply card_le_card_of_injOn (fun n => n/p)
  · intro n hn
    obtain ⟨hn,hd⟩ := mem_filter.mp hn
    have hv : small N < n.minFac := by
      rcases ht n hn with hv|⟨r,hr,hs',_⟩
      · exact hv
      have he := hs'.2.2 p hp hu hd
      exact (hl.not_ge ((Nat.cast_le.mpr (he.le.trans hr)).trans (bounds hc h).1)).elim
    have hw : ((n/p:ℕ):ℝ) * p ≤ N := by
      exact_mod_cast (Nat.div_mul_cancel hd).le.trans (mem_Ioo.mp (mem_filter.mp (hs hn)).1).2.le
    exact (mem_primes (by positivity)).mpr
      ⟨(le_div_iff₀ hz).mpr ((mul_le_mul_of_nonneg_left hl.le (Nat.cast_nonneg _)).trans hw),
        cofactor hc h (hs hn) hv hp hl hd⟩
  intro i hi j hj he
  exact (Nat.div_mul_cancel (mem_filter.mp hi).2).symm.trans
    ((congrArg (· * p) he).trans (Nat.div_mul_cancel (mem_filter.mp hj).2))

theorem small_factor (hc : 0 ≤ C) (h : Ready C N) (hq : 0 < q) (hb : (q:ℝ) ≤ sqrt N)
    (hp : p.Prime) (hd : p ∣ q) (hl : cut C N < p)
    (ht : t ∈ q.primeFactors.erase p) :
    (t:ℝ) ≤ cut C N ∧ (t:ℝ) ≤ AnchorWidths.reach (C+1) N := by
  obtain ⟨hn,ht⟩ := mem_erase.mp ht
  obtain ⟨ht,hd',_⟩ := Nat.mem_primeFactors.mp ht
  have hm := ((Nat.coprime_primes ht hp).mpr hn).mul_dvd_of_dvd_of_dvd hd' hd
  have hv : (t:ℝ)*p ≤ sqrt N := (show (t:ℝ)*p ≤ q by exact_mod_cast Nat.le_of_dvd hq hm).trans hb
  have hL := (h.logs hc).1
  have hi : (t:ℝ) ≤ log N^(C+1) := by
    apply le_of_mul_le_mul_right _ (show 0 < (p:ℝ) from Nat.cast_pos.mpr hp.pos)
    refine (hv.trans (bounds hc h).2.2).trans ?_
    rw [mul_comm]
    exact mul_le_mul_of_nonneg_left hl.le (by positivity)
  have hz := (Real.rpow_le_rpow_of_exponent_le hL (by linarith : C+1 ≤ C+5)).trans h.logbound
  refine ⟨(hi.trans hz).trans (bounds hc h).2.1,hi.trans ?_⟩
  unfold AnchorWidths.reach
  exact (Real.rpow_le_rpow_of_exponent_le hL (by linarith : C+1 ≤ C+1+1)).trans
    (le_mul_of_one_le_left (by positivity) (by norm_num))

theorem merge (hc : 0 ≤ C) (h : Ready C N)
    (hz : 0 < cut C N) (hs : (primes (N / cut C N)).card ≤ cap C N)
    (ha : residual C N A) (ht : ∀ n ∈ A, tidy N n)
    (hr : ∀ p : ℕ, p.Prime → (p:ℝ) ≤ AnchorWidths.reach (C+1) N → (mult A p).card ≤ 1)
    (hd : ∀ x ∈ B, deep C N x) (hb : clean N B) :
    Fits C N (A ∪ B) ∧ Disjoint A B := by
  have hv (x : ℕ) (hx : x ∈ A) := separate hc h (ha.2 hx) (ht x hx)
  have cross (x : ℕ) (hx : x ∈ A) (y : ℕ) (hy : y ∈ B) : x+y ≠ N := by
    intro he
    exact (hv x hx).2 (by rw [show N-x=y by omega];exact hd y hy)
  refine ⟨⟨⟨union_subset ha.1.1.1 hb.1,?_⟩,?_⟩,
    disjoint_left.mpr fun x hx hy => (hv x hx).1 (hd x hy)⟩
  · intro x hx y hy
    rcases mem_union.mp hx with h₁|h₁ <;> rcases mem_union.mp hy with h₂|h₂
    · exact ha.1.1.2 x h₁ y h₂
    · exact cross _ h₁ _ h₂
    · rw [add_comm];exact cross _ h₂ _ h₁
    exact hb.2 _ h₁ _ h₂
  intro q hq hq'
  by_cases hf : ∃ x ∈ B, ¬x.Coprime q
  case neg =>
    refine le_trans (card_le_card ?_) (ha.1.2 q hq hq')
    intro n hn
    obtain ⟨hn,hc'⟩ := mem_filter.mp hn
    exact mem_filter.mpr ⟨(mem_union.mp hn).resolve_right (fun hy => hf ⟨n,hy,hc'⟩),hc'⟩
  obtain ⟨x,hx,hg⟩ := hf
  obtain ⟨p,hp,hpx,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hg
  have hl := least (hd x hx) hp hpx
  have hu := (Nat.cast_le (α:=ℝ) |>.mpr (Nat.le_of_dvd hq hpq)).trans hq'
  have hw {t : ℕ} (hr' : t ∈ q.primeFactors.erase p) := small_factor hc h hq hq' hp hpq hl hr'
  let P := q.primeFactors.erase p
  have hsub : badSet q (A ∪ B) ⊆ mult (A ∪ B) p ∪ P.biUnion (mult A) := by
    intro n hn
    obtain ⟨hn,hn'⟩ := mem_filter.mp hn
    obtain ⟨r,hr',hdr,hq''⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn'
    by_cases he : r = p
    · exact mem_union_left _ (mem_filter.mpr ⟨hn,he ▸ hdr⟩)
    have hh : r ∈ P := mem_erase.mpr ⟨he,Nat.mem_primeFactors.mpr ⟨hr',hq'',hq.ne'⟩⟩
    have ht' := (mem_union.mp hn).resolve_right fun hg =>
      (least (hd n hg) hr' hdr).not_ge (hw hh).1
    exact mem_union_right _ (mem_biUnion.mpr ⟨r,hh,mem_filter.mpr ⟨ht',hdr⟩⟩)
  have h₁ := (multi hc h hz hp hl hu (union_subset ha.1.1.1 hb.1) (by
    intro n hn
    rcases mem_union.mp hn with hn|hn
    · exact ht n hn
    exact Or.inl (Nat.cast_lt (α:=ℝ) |>.mp ((bounds hc h).1.trans_lt (hd n hn).2.2)))).trans hs
  have h₂ := AnchorDemand.grouped P A 1 fun r hr' =>
    hr r (Nat.prime_of_mem_primeFactors (mem_erase.mp hr').2) (hw hr').2
  rw [mul_one] at h₂
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ((Nat.add_le_add h₁ h₂).trans ?_))
  rw [charge,add_comm (cap C N)]
  exact Nat.add_le_add_right (card_le_card (erase_subset _ _)) _

end
end AnchorMerge
