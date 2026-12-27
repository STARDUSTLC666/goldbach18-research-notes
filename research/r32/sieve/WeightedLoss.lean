import WeightedBase
import ActiveLoss
/-! Cancellation of the exact correction. The hitting budget works for any
cover and hence in particular for the set of genuine loss layers. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
set_option exponentiation.threshold 200000
namespace Gold32
open Finset Frontier Gold28
variable {n d u f : ℕ} {S E : Finset ℕ}

theorem active_exact (l : Last n u) (s : Source n d S) :
    struck n S (active n d u) = S :=
  Subset.antisymm (struck_subset _ _ _) (fun a ha => mem_biUnion.mpr (active_cover l s a ha))

theorem cover_spread (dn : n<(d+1)^5) (g : 2048≤n.log2) (s : Source n d S)
    (b : (f:ℚ)*pruneWeight d n*n ≤ 78*(S.card:ℚ)*(n.log2:ℚ)^2)
    (e : Deep n d E) (c : struck n S E = S) :
    (f:ℚ) ≤ 390000*mass E ∧ f*(d+1) ≤ 390000*E.card := by
  have a := union_cost dn g s e
  rw [c] at a
  have hn : 0<n := by
    by_contra! h
    rw [Nat.eq_zero_of_le_zero h,Nat.log2_zero] at g
    omega
  have pos : 0<pruneWeight d n*(n:ℚ) := mul_pos (product_pos d n) (by positivity)
  have m : (f:ℚ) ≤ 390000*mass E := by
    apply le_of_mul_le_mul_right _ pos
    linarith only [a,b]
  have h := low_mass (v:=d+1) (E:=E) (fun p hp => (e p hp).1)
  have t : (f:ℚ)*↑(d+1:ℕ) ≤ 390000*E.card := by
    linarith only [h,mul_le_mul_of_nonneg_right m (Nat.cast_nonneg (α:=ℚ) (d+1))]
  exact ⟨m,by exact_mod_cast t⟩

/-- Each of the two classes may be used when three divides n. -/
theorem active_spread_at (ev : n%2=0) (lo : 2^20000≤n) (l : Last n u)
    (hd : 2^4000≤d) (h : 2^4000*d^39≤n^8) (dn : n<(d+1)^5)
    (hf : f=1 ∨ f=2 ∧ n%3=0) :
    (f:ℚ) ≤ 390000*mass (active n d u) ∧ f*(d+1) ≤ 390000*(active n d u).card := by
  obtain ⟨S,s,b⟩ := weighted_source_at ev lo hd h hf
  exact cover_spread dn (large_bits lo) s b active_deep (active_exact l s)

theorem active_spread (ev : n%2=0) (lo : 2^20000≤n) (l : Last n u) :
    ∃ d : ℕ, 2^4000≤d ∧ 2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧
      n < (d+1)^5 ∧ 1≤390000*mass (active n d u) ∧ d+1≤390000*(active n d u).card := by
  obtain ⟨d,hd,h,w,dn⟩ := Almost.radius39 lo
  refine ⟨d,hd,h,w,dn,?_⟩
  simpa only [Nat.cast_one,one_mul] using
    active_spread_at (f:=1) ev lo l hd h dn (.inl rfl)

theorem active_spread_three (ev : n%2=0) (lo : 2^20000≤n) (l : Last n u) (t : n%3=0) :
    ∃ d : ℕ, 2^4000≤d ∧ 2^4000*d^39 ≤ n^8 ∧ n^8 < 2^4000*(d+1)^39 ∧
      n < (d+1)^5 ∧ 1≤195000*mass (active n d u) ∧ d+1≤195000*(active n d u).card := by
  obtain ⟨d,hd,h,w,dn⟩ := Almost.radius39 lo
  obtain ⟨x,y⟩ := active_spread_at (f:=2) ev lo l hd h dn (.inr ⟨rfl,t⟩)
  rw [Nat.cast_ofNat] at x
  exact ⟨d,hd,h,w,dn,by linarith only [x],by omega⟩

end Gold32
#print axioms Gold32.active_exact
#print axioms Gold32.cover_spread
#print axioms Gold32.active_spread_at
#print axioms Gold32.active_spread
#print axioms Gold32.active_spread_three
