import SparseScale
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Gold32
open Finset Frontier Gold28 Gold29
variable {n d p z k : ℕ} {S E : Finset ℕ}

lemma product_pos (d n : ℕ) : 0<pruneWeight d n :=
  lt_of_lt_of_le zero_lt_one (weight_one _ _)

lemma product_mono (n : ℕ) (le : z≤d) : pruneWeight z n ≤ pruneWeight d n := by
  have sub : z.primesLE ⊆ d.primesLE := by
    intro p hp
    obtain ⟨v,h⟩ := Nat.mem_primesLE.mp hp
    exact Nat.mem_primesLE.mpr ⟨v.trans le,h⟩
  rw [pruneWeight,pruneWeight,←prod_sdiff sub]
  apply le_mul_of_one_le_left (product_pos z n).le
  apply Finset.one_le_prod₀
  intro p _
  unfold pruneFactor
  split
  · next h =>
      have b : (5:ℚ)≤p := by exact_mod_cast h.1
      have : 0<(p:ℚ)-2 := by linarith
      exact le_add_of_nonneg_right (by positivity)
  exact le_rfl

theorem scaled_hit (dn : n<(d+1)^5) (dp : d<p) (pp : p.Prime) (sq : p^2≤n)
    (g : 2048≤n.log2) (s : Source n d S) :
    ((hits n p S).card:ℚ)*p*(n.log2:ℚ)^2 ≤ 5000*pruneWeight d n*n := by
  let k := bits n p
  obtain ⟨hk,l,u,b,c⟩ := scales dn dp pp sq g (k:=k) rfl
  have t := (hit_bound pp (c.trans_lt dp) c l s).trans
    (mul_le_mul_of_nonneg_right (product_mono n c) (by positivity))
  have e : ((hits n p S).card:ℚ)*(k:ℚ)^2 ≤ pruneWeight d n*(625*(2:ℚ)^k) := by
    apply (mul_le_mul_of_nonneg_right t (sq_nonneg (k:ℚ))).trans
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_left (pair_tally_optimized hk) ((product_pos d n).le)
  have v : (p:ℚ)*2^k≤2*n := by exact_mod_cast u
  have x : (n.log2:ℚ)≤2*k := by exact_mod_cast b
  have x2 := pow_le_pow_left₀ (by positivity) x 2
  calc
    _ ≤ ((hits n p S).card:ℚ)*p*(2*k)^2 := mul_le_mul_of_nonneg_left x2 (by positivity)
    _ = 4*p*(((hits n p S).card:ℚ)*k^2) := by ring
    _ ≤ 4*p*(pruneWeight d n*(625*(2:ℚ)^k)) := mul_le_mul_of_nonneg_left e (by positivity)
    _ = 2500*pruneWeight d n*((p:ℚ)*2^k) := by ring
    _ ≤ 2500*pruneWeight d n*(2*n) := mul_le_mul_of_nonneg_left v
      (mul_nonneg (by norm_num) ((product_pos d n).le))
    _ = _ := by ring

def mass (E : Finset ℕ) : ℚ := ∑ p∈E, (1:ℚ)/p
def Deep (n d : ℕ) (E : Finset ℕ) := ∀ p∈E, d<p ∧ p.Prime ∧ p^2≤n
def struck (n : ℕ) (S E : Finset ℕ) := E.biUnion fun p => hits n p S

theorem union_cost (dn : n<(d+1)^5) (g : 2048≤n.log2) (s : Source n d S) (e : Deep n d E) :
    ((struck n S E).card:ℚ)*(n.log2:ℚ)^2 ≤ 5000*pruneWeight d n*n*mass E := by
  have b : (struck n S E).card ≤ ∑ p∈E, (hits n p S).card := card_biUnion_le
  have u : ((struck n S E).card:ℚ) ≤ ∑ p∈E, ((hits n p S).card:ℚ) := by exact_mod_cast b
  apply (mul_le_mul_of_nonneg_right u (sq_nonneg _)).trans
  rw [mass,sum_mul,mul_sum]
  apply sum_le_sum
  intro p hp
  obtain ⟨pd,pr,sq⟩ := e p hp
  rw [mul_one_div,le_div_iff₀ (show (0:ℚ)<p by exact_mod_cast pr.pos)]
  rw [mul_right_comm]
  exact scaled_hit dn pd pr sq g s

lemma low_mass {v : ℕ} (h : ∀ p∈E, v≤p) :
    mass E * v ≤ E.card := by
  rw [mass,sum_mul]
  apply le_trans (b:=∑ _p∈E, (1:ℚ))
  · apply sum_le_sum
    intro p hp
    by_cases u : p=0
    · simp [u]
    have l := h p hp
    rw [div_mul_eq_mul_div,one_mul,div_le_iff₀ (by positivity),one_mul]
    exact_mod_cast l
  simp

theorem struck_subset (n : ℕ) (S E : Finset ℕ) : struck n S E ⊆ S := by
  intro a ha
  obtain ⟨_,_,q⟩ := mem_biUnion.mp ha
  exact (mem_filter.mp q).1

end Gold32
#print axioms Gold32.product_mono
#print axioms Gold32.scaled_hit
#print axioms Gold32.union_cost
#print axioms Gold32.low_mass
