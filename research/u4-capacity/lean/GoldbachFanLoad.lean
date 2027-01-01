import GoldbachFanRows

/-!
# Exact accounting by the smaller prime, including all tables sharing that row
-/

namespace FanLoad
open Finset Filter Real ResidueSwap SemiprimeReduction SwapAveraging CharacterTransfer
  PairedBound PairedAsymptotic PrimeBand
open scoped Classical Topology ComplexConjugate
noncomputable section

open FanScale FanRows TileBlock

def load (U : Finset ℕ) (p : ℕ) : ℝ := (U.filter (fun x => x.minFac = p)).card
def room (N p : ℕ) : ℝ := (primes ((N:ℝ)/p)).card

variable {N p q : ℕ} {U D A : Finset ℕ} {C a : ℝ}

theorem least (hp : p.Prime) (hq : q.Prime) (he : p ≤ q) : (p*q).minFac = p := by
  have h := Nat.minFac_le_of_dvd hp.two_le (dvd_mul_right p q)
  have ht := Nat.minFac_prime (show p*q ≠ 1 from
    ne_of_gt (one_lt_mul_of_lt_of_le hp.one_lt hq.one_lt.le))
  rcases ht.dvd_mul.mp (Nat.minFac_dvd _) with hu|hu
  · exact (Nat.prime_dvd_prime_iff_eq ht hp).mp hu
  have := (Nat.prime_dvd_prime_iff_eq ht hq).mp hu
  omega

theorem part (U P : Finset ℕ) :
    ∑ p ∈ P, load U p = ((U.filter fun x => x.minFac ∈ P).card:ℝ) := by
  rw [← sum_card_fiberwise_eq_card_filter, Nat.cast_sum]
  rfl

theorem split (hs : Shape N D A) (hu : U ⊆ A) (hl : 0 ≤ low a N) (hc : 0 ≤ a)
    (hL : 1 ≤ log N) :
    (U.card:ℝ) = ∑ p ∈ primes (low a N), load U p + ∑ p ∈ window a N, load U p := by
  have hi : primes (low a N) ⊆ primes (sqrt N) := fun p hp =>
    (mem_primes (sqrt_nonneg _)).mpr
      ⟨((mem_primes hl).mp hp).1.trans (cut hc hL).1,((mem_primes hl).mp hp).2⟩
  rw [window,PrimeBand.band,add_comm,sum_sdiff hi,part]
  have h : U.filter (fun x => x.minFac ∈ primes (sqrt N)) = U := by
    apply filter_true_of_mem
    intro x hx
    obtain ⟨ha,hb,hn⟩ := hs.2.1 _ (hu hx)
    exact (mem_primes (sqrt_nonneg _)).mpr
      ⟨le_sqrt_of_sq_le (by exact_mod_cast (Nat.minFac_sq_le_self (by omega) hn).trans hb.le),
        Nat.minFac_prime (by omega)⟩
  rw [h]

theorem small (hs : Shape N D A) (ht : Pass C N D A) (hu : U ⊆ A)
    (hp : p.Prime) (hb : (p:ℝ) ≤ sqrt N) :
    load U p ≤ tolerance C N + 1 := by
  have h : U.filter (fun x => x.minFac = p) ⊆ A.filter (fun x => p ∣ x) := by
    intro x hx
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    exact mem_filter.mpr ⟨hu hx,he ▸ Nat.minFac_dvd x⟩
  exact (Nat.cast_le.mpr (card_le_card h)).trans
    (prime_fiber hp hb (fun _ hd => (hs.1 _ hd).1) hs.2.2.1 ht)

theorem large (hs : Shape N D A) (hu : U ⊆ A) (hl : 0 ≤ low a N)
    (hpow : (smoothScale (a-4) N)^3 ≤ sqrt N) (hp : p ∈ window a N) :
    load U p ≤ room N p := by
  obtain ⟨hc,_,hpr⟩ := (mem_band hl (sqrt_nonneg _)).mp hp
  have h (x : ℕ) (hx : x ∈ U.filter (fun x => x.minFac = p)) :
      x / p ∈ primes (N/(p:ℝ)) ∧ p ∣ x := by
    obtain ⟨hx,he⟩ := mem_filter.mp hx
    obtain ⟨ha,hb,hn⟩ := hs.2.1 _ (hu hx)
    rw [← he] at hc
    obtain ⟨i,j,hi,hj,hij,heq,_,_⟩ := central_of_large_minFac ha hb hn hpow hc
    have h₀ : i = p := (least hi hj hij).symm.trans (by rwa [heq])
    subst i
    rw [← Nat.eq_div_of_mul_eq_right hpr.ne_zero heq]
    refine ⟨(mem_primes (by positivity)).mpr ⟨?_,hj⟩,⟨j,heq.symm⟩⟩
    rw [le_div_iff₀ (Nat.cast_pos.mpr hpr.pos),mul_comm]
    exact_mod_cast (heq.trans_lt hb).le
  apply Nat.cast_le.mpr
  apply card_le_card_of_injOn (fun x => x / p) (fun x hx => (h x hx).1)
  intro x hx y hy he
  exact (Nat.div_mul_cancel (h x hx).2).symm.trans
    ((congrArg (· * p) he).trans (Nat.div_mul_cancel (h y hy).2))

end
end FanLoad
