import GoldbachAnchorLine

/-!
# Simultaneous additions at mutually exclusive prime rows
-/

namespace AnchorJoin
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorLine CensusRows CensusScreen CensusWeighted WholeEnergy PrimeBand

def clear (Y : ℝ) (A : Finset ℕ) := (primes Y).biUnion (mult A)

structure Row (N r : ℕ) (Y : ℝ) : Prop where
  prime : r.Prime
  lower : Y < r
  upper : (r:ℝ) ≤ sqrt N
  lone : ∀ q : ℕ, 0 < q → (q:ℝ) ≤ sqrt N → r ∣ q → ∀ p : ℕ, p.Prime → p ∣ q →
      p = r ∨ (p:ℝ) ≤ Y

variable {C Y : ℝ} {N r p m : ℕ} {A I : Finset ℕ} {T : ℕ → Finset ℕ}

theorem free (hy : 0 ≤ Y) (hp : p.Prime) (hl : (p:ℝ) ≤ Y)
    {n : ℕ} (hn : n ∈ A \ clear Y A) : ¬p ∣ n := by
  obtain ⟨ha,hb⟩ := mem_sdiff.mp hn
  exact fun hd => hb (mem_biUnion.mpr ⟨p,(mem_primes hy).mpr ⟨hl,hp⟩,mem_filter.mpr ⟨ha,hd⟩⟩)

theorem freed (hy : 0 ≤ Y) (h : Fits C N A) (hr : Row N r Y)
    (hp : p.Prime) (hl : (p:ℝ) ≤ Y) (hb : ((r*p:ℕ):ℝ) ≤ sqrt N) :
    (mult (A \ clear Y A) r).card + ((mult A p).card - 1) ≤ cap C N + 1 := by
  let S := mult (A \ clear Y A) r
  have hd : Disjoint S (mult A p) := disjoint_left.mpr fun n hn hm =>
    free hy hp hl (mem_filter.mp hn).1 (mem_filter.mp hm).2
  have hx : S ∪ mult A p ⊆ badSet (r*p) A := by
    intro x hx
    rcases mem_union.mp hx with hx|hx
    · obtain ⟨ha,he⟩ := mem_filter.mp hx
      exact mem_filter.mpr ⟨(mem_sdiff.mp ha).1,Nat.Prime.not_coprime_iff_dvd.mpr
        ⟨r,hr.prime,he,dvd_mul_right _ _⟩⟩
    obtain ⟨ha,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨ha,Nat.Prime.not_coprime_iff_dvd.mpr ⟨p,hp,he,dvd_mul_left _ _⟩⟩
  have he := (card_le_card hx).trans (h.2 _ (Nat.mul_pos hr.prime.pos hp.pos) hb)
  have hv : (r*p).primeFactors.card ≤ 2 := by
    rw [Nat.primeFactors_mul hr.prime.ne_zero hp.ne_zero,hr.prime.primeFactors,hp.primeFactors]
    exact (card_union_le _ _).trans (by simp)
  rw [card_union_of_disjoint hd,charge] at he
  have hu := (card_le_card (show S ⊆ mult A r from filter_subset_filter _ sdiff_subset)).trans
    (quota h hr.prime hr.upper)
  change S.card + _ ≤ _
  omega

theorem safe (hy : 0 ≤ Y) (h : Fits C N A) (hw : ∀ r ∈ I, Row N r Y)
    (ht : ∀ r ∈ I, ∀ x ∈ T r, single N r x)
    (hk : ∀ r ∈ I, (mult (A \ clear Y A) r).card + (T r).card ≤ cap C N + 1)
    (hc : clean N ((A \ clear Y A) ∪ I.biUnion T)) :
    Fits C N ((A \ clear Y A) ∪ I.biUnion T) := by
  refine ⟨hc,?_⟩
  intro q hq hb
  by_cases hv : ∃ r ∈ I, r ∣ q
  · obtain ⟨r,hr,hd⟩ := hv
    have hf := hw r hr
    have hs : badSet q ((A \ clear Y A) ∪ I.biUnion T) ⊆
        mult (A \ clear Y A) r ∪ T r := by
      intro x hx
      obtain ⟨hx,hn⟩ := mem_filter.mp hx
      rcases mem_union.mp hx with hx|hx
      · obtain ⟨p,hp,hpx,hpq⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
        have he := (hf.lone q hq hb hd p hp hpq).resolve_right fun hl =>
          free hy hp hl hx hpx
        exact mem_union_left _ (mem_filter.mpr ⟨hx,he ▸ hpx⟩)
      obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
      have hg := hw s hs
      have he := (hf.lone q hq hb hd s hg.prime (touches (ht s hs x hx) hq hb hn)).resolve_right
        hg.lower.not_ge
      exact mem_union_right _ (he ▸ hx)
    have hm := Nat.mem_primeFactors.mpr ⟨hf.prime,hd,hq.ne'⟩
    have hl := card_pos.mpr (show q.primeFactors.Nonempty from ⟨r,hm⟩)
    refine (card_le_card hs).trans ((card_union_le _ _).trans ((hk r hr).trans ?_))
    unfold charge
    omega
  refine le_trans (card_le_card ?_) (h.2 q hq hb)
  intro x hx
  obtain ⟨hx,hn⟩ := mem_filter.mp hx
  rcases mem_union.mp hx with hx|hx
  · exact mem_filter.mpr ⟨(mem_sdiff.mp hx).1,hn⟩
  obtain ⟨s,hs,hx⟩ := mem_biUnion.mp hx
  exact (hv ⟨s,hs,touches (ht s hs x hx) hq hb hn⟩).elim

end
end AnchorJoin
