import WeightedLoss
/-! One source works simultaneously for all prescribed sets of deep primes. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option exponentiation.threshold 200000
namespace Gold32
open Finset Frontier Gold28
variable {n d : ℕ} {S E : Finset ℕ}

theorem remainder_mem {a : ℕ} :
    a∈S\struck n S E ↔ a∈S ∧ ∀ p∈E, ¬p∣a ∧ ¬p∣n-a := by
  constructor
  · intro h
    obtain ⟨ha,hb⟩ := mem_sdiff.mp h
    refine ⟨ha,fun p hp => ?_⟩
    have v : ¬(p∣a ∨ p∣n-a) := fun v =>
      hb (mem_biUnion.mpr ⟨p,hp,mem_filter.mpr ⟨ha,v⟩⟩)
    exact not_or.mp v
  rintro ⟨ha,h⟩
  refine mem_sdiff.mpr ⟨ha,?_⟩
  intro v
  obtain ⟨p,hp,hx⟩ := mem_biUnion.mp v
  exact not_or.mpr (h p hp) (mem_filter.mp hx).2

theorem small_by_card (e : Deep n d E) (small : 780000*E.card≤d+1) :
    780000*mass E ≤ 1 := by
  have a := low_mass (v:=d+1) (E:=E) (fun p hp => (e p hp).1)
  have b : 780000*(E.card:ℚ)≤↑(d+1:ℕ) := by exact_mod_cast small
  apply le_of_mul_le_mul_right _ (by positivity : (0:ℚ)<↑(d+1:ℕ))
  linarith only [a,b]

theorem avoid_source (dn : n<(d+1)^5) (g : 2048≤n.log2)
    (s : Source n d S) (b : pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2)
    (e : Deep n d E) (small : 780000*mass E ≤ 1) :
    S.card ≤ 2*(S\struck n S E).card ∧
      pruneWeight d n*n ≤ 156*((S\struck n S E).card:ℚ)*(n.log2:ℚ)^2 ∧
      Source n d (S\struck n S E) ∧
      ∀ a∈S\struck n S E, ∀ p∈E, ¬p∣a ∧ ¬p∣n-a := by
  have bp : 0<(n.log2:ℚ) := by exact_mod_cast (by omega : 0<n.log2)
  have h := union_cost dn g s e
  have a := mul_le_mul_of_nonneg_left small
    (mul_nonneg (product_pos d n).le (Nat.cast_nonneg (α:=ℚ) n))
  have half : 2*((struck n S E).card:ℚ) ≤ S.card := by
    apply le_of_mul_le_mul_right _ (pow_pos bp 2)
    linarith only [h,a,b]
  have y : 2*(struck n S E).card ≤ S.card := by exact_mod_cast half
  have z := card_sdiff_add_card_eq_card (struck_subset n S E)
  have r : S.card ≤ 2*(S\struck n S E).card := by omega
  have t : (S.card:ℚ)≤2*((S\struck n S E).card:ℚ) := by exact_mod_cast r
  refine ⟨r,?_,fun i hi => s i (mem_sdiff.mp hi).1,fun i hi => (remainder_mem.mp hi).2⟩
  linarith only [b,mul_le_mul_of_nonneg_right t (sq_nonneg (n.log2:ℚ))]

theorem weighted_avoid (ev : n%2=0) (lo : 2^20000≤n) :
    ∃ (d : ℕ) (S : Finset ℕ), 2^4000≤d ∧
      2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧ n < (d+1)^5 ∧
      Source n d S ∧ pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2 ∧
      ∀ E : Finset ℕ, Deep n d E → 780000*mass E ≤ 1 →
        S.card ≤ 2*(S\struck n S E).card ∧
        pruneWeight d n*n ≤ 156*((S\struck n S E).card:ℚ)*(n.log2:ℚ)^2 ∧
        Source n d (S\struck n S E) ∧
        ∀ a∈S\struck n S E, ∀ p∈E, ¬p∣a ∧ ¬p∣n-a := by
  obtain ⟨d,S,hd,h,w,dn,s,b⟩ := weighted_source ev lo
  exact ⟨d,S,hd,h,w,dn,s,b,fun _ e => avoid_source dn (large_bits lo) s b e⟩

end Gold32
#print axioms Gold32.remainder_mem
#print axioms Gold32.small_by_card
#print axioms Gold32.avoid_source
#print axioms Gold32.weighted_avoid
