import GoldbachAnchorPack

/-!
# Products with exactly one prime divisor in the principal tests
-/

namespace AnchorLine
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack WholeEnergy PrimeBand CensusRows CensusScreen CensusWeighted

def single (N p x : ℕ) : Prop :=
  x ∈ columns N ∧ x.minFac = p ∧ ∀ t : ℕ, t.Prime → (t:ℝ) ≤ sqrt N → t ∣ x → t = p

def fresh (N p : ℕ) (A : Finset ℕ) (x : ℕ) : Prop :=
  single N p x ∧ x+x ≠ N ∧ x ∉ A ∧ N-x ∉ A

variable {N r p s q x : ℕ} {C : ℝ} {A B : Finset ℕ}

theorem product (hr : r.Prime) (hb : (r:ℝ) ≤ sqrt N) (hs : s.Prime)
    (hu : sqrt N < (s:ℝ)) (hv : r*s < N) : single N r (r*s) := by
  refine ⟨mem_filter.mpr ⟨mem_Ioo.mpr
    ⟨hr.two_le.trans (Nat.le_mul_of_pos_right _ hs.pos),hv⟩,
    Nat.not_prime_mul hr.ne_one hs.ne_one⟩,FanLoad.least hr hs
      (Nat.cast_le (α:=ℝ) |>.mp (hb.trans hu.le)),?_⟩
  intro t ht hl hd
  rcases ht.dvd_mul.mp hd with h|h
  · exact (Nat.prime_dvd_prime_iff_eq ht hr).mp h
  have he := (Nat.prime_dvd_prime_iff_eq ht hs).mp h
  exact (hu.not_ge (he ▸ hl)).elim

theorem touches (hh : single N p x) (hq : 0 < q) (hb : (q:ℝ) ≤ sqrt N)
    (h : ¬x.Coprime q) : p ∣ q := by
  obtain ⟨t,ht,hd,hq'⟩ := Nat.Prime.not_coprime_iff_dvd.mp h
  have he := hh.2.2 t ht ((Nat.cast_le.mpr (Nat.le_of_dvd hq hq')).trans hb) hd
  exact he ▸ hq'

theorem clashes (hx : fresh N p A x) {y : ℕ} (hy : y ∈ A) : x+y ≠ N := by
  intro he
  exact hx.2.2.2 (by rw [show N-x=y by omega];exact hy)

theorem insert_clean (ha : clean N A) (hx : fresh N r A x) :
    clean N (insert x A) := by
  refine ⟨insert_subset hx.1.1 ha.1,?_⟩
  intro i hi j hj
  rcases mem_insert.mp hi with h₁|h₁ <;> rcases mem_insert.mp hj with h₂|h₂
  · rw [h₁,h₂];exact hx.2.1
  · rw [h₁];exact clashes hx h₂
  · rw [h₂,add_comm];exact clashes hx h₁
  exact ha.2 i h₁ j h₂

theorem update (h : Fits C N A) (hx : fresh N r A x) {y : ℕ}
    (hy : y ∈ A) (hd : r ∣ y) : Fits C N (insert x (A.erase y)) := by
  have hc := insert_clean h.1 hx
  have hh : insert x (A.erase y) ⊆ insert x A := insert_subset (mem_insert_self _ _) ((erase_subset _ _).trans (subset_insert _ _))
  refine ⟨⟨hh.trans hc.1,fun i hi j hj => hc.2 _ (hh hi) _ (hh hj)⟩,?_⟩
  intro q hq hb
  have hq' := h.2 q hq hb
  by_cases hu : x.Coprime q
  · refine le_trans (card_le_card ?_) hq'
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    rcases mem_insert.mp hi with rfl|hi
    · exact (hn hu).elim
    exact mem_filter.mpr ⟨(mem_erase.mp hi).2,hn⟩
  have hv : y ∈ badSet q A := by
    have hr : r.Prime := Nat.minFac_prime (mem_Ioo.mp (mem_filter.mp hx.1.1).1).1.ne' |>
      fun hp => hx.1.2.1 ▸ hp
    exact mem_filter.mpr ⟨hy,Nat.Prime.not_coprime_iff_dvd.mpr
      ⟨r,hr,hd,touches hx.1 hq hb hu⟩⟩
  have hs : badSet q (insert x (A.erase y)) ⊆ insert x ((badSet q A).erase y) := by
    intro i hi
    obtain ⟨hi,hn⟩ := mem_filter.mp hi
    rcases mem_insert.mp hi with rfl|hi
    · exact mem_insert_self _ _
    obtain ⟨hh,hi⟩ := mem_erase.mp hi
    exact mem_insert_of_mem (mem_erase.mpr ⟨hh,mem_filter.mpr ⟨hi,hn⟩⟩)
  exact (card_le_card hs).trans ((card_insert_le _ _).trans
    ((card_erase_add_one hv).le.trans hq'))

end
end AnchorLine
