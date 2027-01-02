import GoldbachAnchorGain

/-!
# Two exchanges force at most one multiple per small prime
-/

namespace AnchorTiny
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PeriodicSieve PrimeFamilies
open scoped Classical Topology ComplexConjugate
noncomputable section

open AnchorPack AnchorDemand AnchorWidths AnchorJoin AnchorGain AnchorHoles MarkedUniform CensusRows CensusWindow PrimeBand

variable {a C : ℝ} {N p : ℕ} {A : Finset ℕ}

theorem many (hc : 0 ≤ C) (ha : C ≤ a) (hh : a ≤ C+2) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Fits C N A → levelZ N ^ 14 ≤ (rich a N A).card := by
  filter_upwards [AnchorHoles.many hc ha,AnchorScale.ready hc] with N h hn
  intro he A hA
  have hu := (AnchorWidths.scale hc hn hh).trans (h he A hA)
  have hl : (256:ℝ) ≤ levelZ N := by linarith only [(hn.logs hc).2.2]
  have hx := mul_le_mul_of_nonneg_right hl (by positivity : 0 ≤ (levelZ N:ℝ)^14)
  rw [← pow_succ'] at hx
  exact_mod_cast (show (levelZ N:ℝ)^14 ≤ ((rich a N A).card:ℝ) by exact le_of_mul_le_mul_left (hx.trans hu) (by norm_num : (0:ℝ)<256))

theorem bound (hc : 0 ≤ C) (h : AnchorScale.Ready C N) (ha : a ≤ C+2)
    (ht : C+1 ≤ a) (hw : Ready a N) (hf : Stable C N A)
    (hr : levelZ N ^ 14 ≤ (rich a N A).card)
    {M : ℕ} (hb : ∀ t : ℕ, t.Prime → (t:ℝ) ≤ width a N → (mult A t).card ≤ M)
    (hp : p.Prime) (hl : (p:ℝ) ≤ reach a N) :
    levelZ N ^ 14 * ((mult A p).card - 1) ≤ levelZ N * M := by
  have hv := zero_lt_one.trans_le hw.log1
  have hy : 0 ≤ width a N := by unfold width;positivity
  have hz : (primes (width a N)).card ≤ levelZ N := by
    have hsub : primes (width a N) ⊆ Ioc 0 (levelZ N) := by
      intro t hq
      obtain ⟨ht,hp⟩ := (mem_primes hy).mp hq
      exact mem_Ioc.mpr ⟨hp.pos,Nat.cast_le (α:=ℝ) |>.mp (ht.trans (low_width hc h ha))⟩
    simpa using card_le_card hsub
  refine (Nat.mul_le_mul_right _ hr).trans ((gain hc h ha ht hw hf hp hl).trans ?_)
  refine (grouped (primes (width a N)) A M ?_).trans (Nat.mul_le_mul_right M hz)
  intro t hq
  obtain ⟨ht,hp⟩ := (mem_primes hy).mp hq
  exact hb t hp ht

theorem boost {z m k : ℕ} (hz : 2 ≤ z)
    (hh : z^14 * (m-1) ≤ z * (z^k+1)) :
    z^14 * (m-1) ≤ z^(k+2) := by
  have hv : 1 ≤ z^k := one_le_pow₀ (by omega)
  have hw : z^k + 1 ≤ z^(k+1) := by
    rw [pow_succ]
    exact (show z^k+1 ≤ z^k*2 by omega).trans (Nat.mul_le_mul_left _ hz)
  exact hh.trans ((Nat.mul_le_mul_left z hw).trans_eq (pow_succ' _ _).symm)

theorem rigid (hc : 0 ≤ C) :
    ∀ᶠ N : ℕ in atTop, Even N → ∀ A, Stable C N A → ∀ p : ℕ, p.Prime →
      (p:ℝ) ≤ reach (C+1) N → (mult A p).card ≤ 1 := by
  filter_upwards [AnchorScale.ready hc,CensusWindow.ready (show 0 ≤ C+2 by linarith),
    CensusWindow.ready (show 0 ≤ C+1 by linarith),
    many hc (show C ≤ C+2 by linarith) le_rfl,
    many hc (show C ≤ C+1 by linarith) (by linarith)] with N h h₂ h₁ hm hn
  intro he A hf p hp hl
  have hz : 2 ≤ levelZ N := by exact_mod_cast (show (2:ℝ) ≤ levelZ N by linarith only [(h.logs hc).2.2])
  have ub (t : ℕ) (ht : t.Prime) (hu : (t:ℝ) ≤ width (C+2) N) :
      (mult A t).card ≤ levelZ N ^ 18 + 1 := by
    have hq := ((low_width hc h le_rfl).trans
      ((le_self_pow₀ ((h.logs hc).1.trans (h.logs hc).2.1) (by decide : (16:ℕ) ≠ 0)).trans
        (h.root hc).1))
    have hv : cap C N ≤ levelZ N ^ 18 := Nat.cast_le (α:=ℝ) |>.mp (by
      rw [Nat.cast_pow]
      exact (Nat.floor_le (zero_le_one.trans (h.test hc).1)).trans (h.test hc).2)
    exact (quota hf.1 ht (hu.trans hq)).trans (Nat.add_le_add_right hv 1)
  have ub' (t : ℕ) (ht : t.Prime) (hu : (t:ℝ) ≤ width (C+1) N) :
      (mult A t).card ≤ levelZ N ^ 6 + 1 := by
    have g := bound hc h le_rfl (by linarith) h₂ hf (hm he A hf.1) ub ht
      (hu.trans (nested h₂.hl))
    have hq := boost hz (k:=18) g
    rw [show 18+2 = (14+6:ℕ) by decide,pow_add] at hq
    have := Nat.le_of_mul_le_mul_left hq (show 0 < levelZ N ^ 14 by positivity)
    omega
  have g := bound hc h (by linarith : C+1 ≤ C+2) le_rfl h₁ hf (hn he A hf.1) ub' hp hl
  have hq := boost hz (k:=6) g
  by_contra! hv
  have hi := Nat.mul_le_mul_left (levelZ N ^ 14) (show 1 ≤ (mult A p).card - 1 by omega)
  rw [mul_one] at hi
  exact (pow_lt_pow_right₀ (show 1 < levelZ N from hz)
    (by decide : (6:ℕ)+2 < 14)).not_ge (hi.trans hq)

end
end AnchorTiny
