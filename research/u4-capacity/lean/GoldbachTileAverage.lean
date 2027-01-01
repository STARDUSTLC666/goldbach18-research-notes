import GoldbachTileParts

/-!
# At most a table size squared exceptional primes for the joint fourth moment
-/

namespace TileAverage
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic
open scoped Classical Topology ComplexConjugate
noncomputable section

open TileBlock TilePairs TileParts TileSpread TilePrimes OrbitOdd

def load (p : ℕ) (T : Finset Table) (F : Blocks) := ∑ b ∈ T, collisions p (F b)
def regular (m p : ℕ) (T : Finset Table) (F G : Blocks) :=
  load p T F + load p T G ≤ 38*T.card*(m:ℝ)^2

variable {N m p : ℕ} {Q D A : Finset ℕ} {T : Finset Table} {F G : Blocks}

theorem mean (hn : 1 ≤ N) (hq : pool N Q) (hf : Part N m A T F) :
    ∑ p ∈ Q, load p T F ≤ T.card * (16*Q.card*(m:ℝ)^2 + 3*(m:ℝ)^4) := by
  unfold load
  rw [sum_comm,← nsmul_eq_mul,← sum_const]
  refine sum_le_sum fun b hb => ?_
  simpa only [hf.size b hb] using TileSpread.mean hn hq (hf.simple b hb)

theorem limit (hn : 1 ≤ N) (hq : pool N Q) (hf : Part N m A T F) (hg : Part N m D T G)
    (hb : ∀ p ∈ Q, ¬regular m p T F G) : (Q.card:ℝ) ≤ (m:ℝ)^2 := by
  by_contra! hh
  have hn' : Q.Nonempty := card_pos.mp (by exact_mod_cast (sq_nonneg (m:ℝ)).trans_lt hh)
  have h := sum_lt_sum_of_nonempty hn' fun p hp => lt_of_not_ge (hb p hp)
  rw [sum_const,nsmul_eq_mul,sum_add_distrib] at h
  have hs := mul_le_mul_of_nonneg_left hh.le (by positivity : 0 ≤ (T.card:ℝ)*m^2)
  linarith only [mean hn hq hf,mean hn hq hg,hs,h]

theorem tail (hn : 1 ≤ N) (hq : pool N Q) (hf : Part N m A T F) (hg : Part N m D T G) :
    ((Q.filter fun p => ¬ regular m p T F G).card:ℝ) ≤ (m:ℝ)^2 :=
  limit hn (fun p hp => hq p (mem_filter.mp hp).1) hf hg fun _ hp => (mem_filter.mp hp).2

theorem choose (hn : 1 ≤ N) (hq : pool N Q) (hv : (m:ℝ)^2 < Q.card)
    (hf : Part N m A T F) (hg : Part N m D T G) :
    ∃ p ∈ Q, regular m p T F G := by
  by_contra! h
  exact hv.not_ge (limit hn hq hf hg h)

def val (F G : Blocks) (b : Table) (χ : DirichletCharacter ℂ p) :=
  ‖test χ (F b) - test χ (G b)‖^2

theorem fourth [NeZero p] (hr : regular m p T F G) :
    ∑ b ∈ T, ∑ χ ∈ oddSet p, val F G b χ ^ 2 ≤ 304*p*T.card*(m:ℝ)^2 := by
  have h := sum_le_sum (s:=T) fun b _ => TileFourth.difference p (G b) (F b)
  rw [← mul_sum,sum_add_distrib] at h
  unfold val
  simp only [← pow_mul,show (2:ℕ)*2 = 4 from rfl]
  exact h.trans ((mul_le_mul_of_nonneg_left hr (by positivity : 0 ≤ 8*(p:ℝ))).trans_eq (by ring))

end
end TileAverage
