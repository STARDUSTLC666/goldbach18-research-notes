import GoldbachOffsetSieve

/-!
# An independent reference law on a reduced residue and a full set of hits

It is only a comparison measure. We make no independence hypothesis
about the actual deletions, additions, residues or incidences.
-/

namespace PatternLaw
open Filter Finset Real PrimeFamilies MaskAverage ProfileDivisors
open scoped Classical
noncomputable section

abbrev Label := ℕ × Finset ℕ

def legal (N q : ℕ) (W : Finset ℕ) :=
  W ⊆ (small N).primesLE ∧ ∀ p ∈ W, ¬p ∣ N ∧ ¬p ∣ q

def sample (N q : ℕ) (W : Finset ℕ) (n : ℕ) : Label := (n % q, hits N W n)
def units (q : ℕ) := (range q).filter fun r => q.Coprime r
def space (q : ℕ) (W : Finset ℕ) := units q ×ˢ W.powerset
def chance (p : ℕ) : ℝ := ((p:ℝ)-1)⁻¹
def hit (H : Finset ℕ) := ∏ p ∈ H, chance p
def miss (J : Finset ℕ) := ∏ p ∈ J, (1 - chance p)
def pattern (W H : Finset ℕ) := hit H * miss (W \ H)
def atom (q : ℕ) (W : Finset ℕ) (v : Label) := pattern W v.2 / q.totient
def prob (q : ℕ) (W : Finset ℕ) (E : Finset Label) := ∑ v ∈ E, atom q W v
def event (N q : ℕ) (W : Finset ℕ) (E : Finset Label) (S : Finset ℕ) :=
  S.filter fun n => sample N q W n ∈ E

theorem good_of {N q : ℕ} {W : Finset ℕ} (h : legal N q W) : good W :=
  fun _ hp => (Nat.mem_primesLE.mp (h.1 hp)).2

theorem three {N q : ℕ} {W : Finset ℕ} (he : Even N) (h : legal N q W)
    (p : ℕ) (hp : p ∈ W) : 3 ≤ p := by
  have h₂ := (good_of h p hp).two_le
  have hn : p ≠ 2 := fun e => (h.2 p hp).1 (e.symm ▸ even_iff_two_dvd.mp he)
  omega

theorem unit_pos {q : ℕ} (hq : 1 ≤ q) : 0 < (q.totient:ℝ) :=
  Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)

theorem hit_eq {H : Finset ℕ} (hh : good H) :
    hit H = ((value H).totient:ℝ)⁻¹ := by
  have h := EulerCover.euler hh.sq hh.pos (fun _ => (1:ℝ))
  simpa only [hh.pf,prod_const_one,one_div,hit,chance] using h.symm

theorem hit_pos {H : Finset ℕ} (hh : good H) : 0 < hit H := by
  rw [hit_eq hh]
  exact inv_pos.mpr (unit_pos hh.pos)

theorem miss_pos {J : Finset ℕ} (h : ∀ p ∈ J, 3 ≤ p) : 0 < miss J := by
  refine prod_pos fun p hp => sub_pos.mpr ?_
  have h₁ : (3:ℝ) ≤ p := by exact_mod_cast h p hp
  rw [chance]
  exact inv_lt_one_of_one_lt₀ (by linarith)

theorem pattern_pos {N q : ℕ} {W H : Finset ℕ} (he : Even N) (h : legal N q W)
    (hh : H ⊆ W) : 0 < pattern W H :=
  mul_pos (hit_pos ((good_of h).sub hh))
    (miss_pos fun p hp => three he h p (Finset.mem_sdiff.mp hp).1)

theorem atom_pos {N q : ℕ} {W : Finset ℕ} (he : Even N) (hq : 1 ≤ q)
    (h : legal N q W) {v : Label} (hv : v ∈ space q W) : 0 < atom q W v :=
  div_pos (pattern_pos he h (mem_powerset.mp (mem_product.mp hv).2)) (unit_pos hq)

theorem patterns_one (W : Finset ℕ) : ∑ H ∈ W.powerset, pattern W H = 1 := by
  unfold pattern hit miss
  rw [← prod_add chance (fun p => 1 - chance p)]
  simp

theorem total {q : ℕ} (hq : 1 ≤ q) (W : Finset ℕ) : prob q W (space q W) = 1 := by
  have hu : (units q).card = q.totient := (Nat.totient_eq_card_coprime q).symm
  rw [prob,space,sum_product]
  simp only [atom,← sum_div,patterns_one,sum_const,nsmul_eq_mul,hu]
  field_simp [(unit_pos hq).ne']

theorem prod_dvd {N n : ℕ} (hn : n < N) {W : Finset ℕ} (hw : good W) :
    value (hits N W n) ∣ N-n := by
  have hg : good (hits N W n) := hw.sub (filter_subset _ _)
  rw [dvd_value hg.sq (Nat.sub_pos_of_lt hn).ne',hg.pf]
  exact fun p hp => Nat.mem_primeFactors.mpr
    ⟨hg _ hp,(mem_filter.mp hp).2,(Nat.sub_pos_of_lt hn).ne'⟩

theorem prod_coprime {N q : ℕ} {W H : Finset ℕ} (h : legal N q W) (hh : H ⊆ W) :
    q.Coprime (value H) := by
  by_contra hn
  obtain ⟨p,hp,hq,hd⟩ := Nat.Prime.not_coprime_iff_dvd.mp hn
  have hg := (good_of h).sub hh
  have hm := Nat.mem_primeFactors.mpr ⟨hp,hd,hg.pos.ne'⟩
  rw [hg.pf] at hm
  exact (h.2 _ (hh hm)).2 hq

end
end PatternLaw
