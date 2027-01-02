import GoldbachEchoPairs
import GoldbachEchoShape

/-!
# Transferring shifted convolution counts through the original tests
-/

namespace EchoTransfer
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open EchoPairs EchoShape PeriodicSieve

def row (V : Finset ℕ) (t a x : ℕ) : ℝ :=
  t * (((V.filter fun y => x+y ≡ a [MOD t]).card):ℝ)

def error (C : ℝ) (N : ℕ) : ℝ := 8*N*sqrt (sqrt N)*tolerance C N

variable {N t : ℕ} {C : ℝ} {D A U V : Finset ℕ}

theorem rows (U V : Finset ℕ) (t a : ℕ) :
    scaled U V t a = ∑ x ∈ U, row V t a x := by
  unfold scaled sums row
  simp only [card_filter,sum_product,Nat.cast_sum,Nat.cast_ite,Nat.cast_one,Nat.cast_zero,mul_sum]

theorem commute (U V : Finset ℕ) (t a : ℕ) :
    scaled U V t a = scaled V U t a := by
  simp only [scaled,sums,card_filter,sum_product]
  rw [sum_comm]
  congr 2
  exact sum_congr rfl fun y _ => sum_congr rfl fun x _ => by rw [add_comm x y]

theorem periodic (V : Finset ℕ) (t a : ℕ) : PeriodicAt t (row V t a) := by
  intro x y he
  have H : V.filter (fun z => x+z ≡ a [MOD t]) = V.filter (fun z => y+z ≡ a [MOD t]) := by
    ext z
    simp only [mem_filter]
    exact and_congr_right fun _ => ⟨fun h => (he.symm.add_right z).trans h,
      fun h => (he.add_right z).trans h⟩
  rw [row,row,H]

theorem bound (hv : V ⊆ range N) (hu : t ≤ N) (a x : ℕ) :
    |row V t a x| ≤ 2*N := by
  let W := V.filter fun y => x+y ≡ a [MOD t]
  have hh : W.card ≤ N/t+1 := by
    rw [← card_range (N/t+1)]
    apply card_le_card_of_injOn (fun y => y/t)
    · intro y hy
      exact mem_range.mpr (Nat.lt_succ_of_le
        (Nat.div_le_div_right (mem_range.mp (hv (mem_filter.mp hy).1)).le))
    intro y hy z hz he
    exact ArcFiber.equal he (Nat.ModEq.add_left_cancel (Nat.ModEq.refl x)
      ((mem_filter.mp hy).2.trans (mem_filter.mp hz).2.symm))
  have hw : t*W.card ≤ 2*N := by
    refine (Nat.mul_le_mul_left t hh).trans ?_
    rw [mul_add,mul_one]
    have := Nat.mul_div_le N t
    omega
  change |(t:ℝ)*(W.card:ℝ)| ≤ _
  rw [abs_of_nonneg (by positivity)]
  exact_mod_cast hw

theorem compare (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hv : V ⊆ range N)
    (hp : 0 < t) (hr : (t:ℝ) ≤ sqrt N) (a : ℕ) :
    |scaled D V t a - scaled A V t a| ≤ error C N := by
  have hu : t ≤ N := Nat.cast_le.mp (hr.trans
    (Real.sqrt_le_self_iff.mpr (Or.inr (by exact_mod_cast hn))))
  rw [rows,rows,error]
  refine (RootTransfer.periodic hc hl hs ht hp hr (periodic V t a) (bound hv hu a)).trans ?_
  have hT : 0 ≤ tolerance C N := by unfold tolerance;positivity
  linarith only [mul_le_mul_of_nonneg_right (sqrt_le_sqrt hr)
    (show 0 ≤ (N:ℝ)*tolerance C N by positivity)]

theorem switch (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A) (hu : U ⊆ range N)
    (hp : 0 < t) (hr : (t:ℝ) ≤ sqrt N) (a : ℕ) :
    |scaled U (after N D A) t a - scaled U (original N) t a| ≤ error C N := by
  rw [commute U,commute U,rows,rows,after,sum_union (separate hs)]
  have he := sum_sdiff (f:=row U t a) (deletion hs)
  rw [← he,add_sub_add_left_eq_sub,abs_sub_comm,← rows,← rows]
  exact compare hc hn hl hs ht hu hp hr a

theorem both (hc : 0 ≤ C) (hn : 1 ≤ N) (hl : 1 ≤ log N)
    (hs : Shape N D A) (ht : Tests C N D A)
    (hp : 0 < t) (hr : (t:ℝ) ≤ sqrt N) (a : ℕ) :
    |scaled A (after N D A) t a - scaled D (original N) t a| ≤ 2*error C N := by
  refine (abs_sub_le _ (scaled A (original N) t a) _).trans ?_
  rw [two_mul]
  exact add_le_add (switch hc hn hl hs ht (added hs) hp hr a)
    (by rw [abs_sub_comm];exact compare hc hn hl hs ht (before N) hp hr a)

end
end EchoTransfer
