import SeedKeys57
import SeedBatch56
/-! Distances from opposite sides of the same trajectory are coupled:
on a shifted interval their product cannot be smaller than the product
of all offset primes.  The threshold can be split arbitrarily. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {T X Y P r : ℕ} {R : Repeats}

def primeProduct (X Y : ℕ) := ∏ r ∈ primes X Y, r

lemma primeProduct_dvd (h : ∀ r ∈ primes X Y, r ∣ d) : primeProduct X Y ∣ d := by
  suffices H : ∀ S : Finset ℕ, (∀ t ∈ S, Nat.Prime t ∧ t ∣ d) → (∏ t ∈ S,t) ∣ d by
    exact H _ (fun t ht => ⟨(mem_filter.mp ht).2,h _ ht⟩)
  intro S
  induction S using Finset.induction_on with
  | empty => simp
  | @insert t S out ih =>
    intro hyp
    obtain ⟨pr,dv⟩ := hyp _ (mem_insert_self _ _)
    have tail (s : ℕ) (hs : s ∈ S) := hyp s (mem_insert_of_mem hs)
    rw [prod_insert out]
    apply Nat.Coprime.mul_dvd_of_dvd_of_dvd _ dv (ih tail)
    apply Nat.coprime_prod_right_iff.mpr
    intro s hs
    exact (Nat.coprime_primes pr (tail s hs).1).mpr (by rintro rfl;exact out hs)

lemma Guard.small {m : ℕ} (g : Guard R m)
    (pr : r.Prime) (hi : r ≤ T) (eq : m=T+r ∨ m=T-r)
    (cov : covers P T) (rep : R i j) (lt : i < j) (low : (j-i).toNat ≤ P) :
    r ∣ (j-i).toNat := by
  obtain ⟨f,pf,dv,all⟩ := g
  have hit := all i j rep
  have u := Nat.le_of_dvd (show 0 < (j-i).toNat by omega) hit
  have div := cov _ (u.trans low) pf
  have d : f ∣ r := by
    rcases eq with e|e
    · rw [e] at dv
      exact (Nat.dvd_add_right div).mp dv
    have s := Nat.dvd_sub div dv
    rwa [show T-m=r by omega] at s
  rwa [((Nat.dvd_prime pr).mp d).resolve_left pf.ne_one] at hit

variable {s t : ℤ}
variable (h : Transfer M o z (T+Y) (T-Y) (T+X) (T-X) n x y L)
include h in
theorem Transfer.product (big : Y ≤ T) (cov : covers (primeProduct X Y) T)
    (l : Left (T+Y) (T+X) (T-X) y L i j)
    (r : Right (T+Y) (T-Y) (T+X) (T-X) y L s t) :
    primeProduct X Y ≤ (j-i).toNat*(t-s).toNat := by
  have lp := l.2.1
  have rp := r.2.1
  have pos : 0 < (j-i).toNat*(t-s).toNat := Nat.mul_pos (by omega) (by omega)
  by_contra! e
  have lhi := (Nat.le_mul_of_pos_right (j-i).toNat (by omega : 0 < (t-s).toNat)).trans e.le
  have rhi := (Nat.le_mul_of_pos_left (t-s).toNat (by omega : 0 < (j-i).toNat)).trans e.le
  apply e.not_ge
  apply Nat.le_of_dvd pos
  apply primeProduct_dvd
  intro f hf
  obtain ⟨m,pr⟩ := mem_filter.mp hf
  obtain ⟨lo,hi⟩ := mem_Ioc.mp m
  rcases h.joint (r:=T+f) (by omega) (by omega) with ⟨_,g⟩|g
  · exact dvd_mul_of_dvd_left (g.small pr (by omega) (.inl rfl) cov l lp lhi) _
  exact dvd_mul_of_dvd_right (g.small pr (by omega) (.inr (by omega)) cov r rp rhi) _

include h in
theorem Transfer.split (big : Y ≤ T) (cov : covers (primeProduct X Y) T)
    (hu : 0 < u) (hv : 0 < v) (price : u*v ≤ primeProduct X Y) :
    Nonempty (Keys k ((T+Y)/u+4) (T+Y) n) ∨ Nonempty (Keys k ((T-Y)/v+4) (T-Y) n) := by
  by_cases low : ∀ i j, Left (T+Y) (T+X) (T-X) y L i j → u ≤ (j-i).toNat
  · exact .inl (h.keyL hu low)
  push Not at low
  obtain ⟨i,j,l,sl⟩ := low
  right
  apply h.keyR hv
  intro s t r
  by_contra! sr
  have bigger := price.trans (h.product big cov l r)
  have smaller := (Nat.mul_le_mul_left (j-i).toNat sr.le).trans_lt (Nat.mul_lt_mul_of_pos_right sl hv)
  exact smaller.not_ge bigger

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.Transfer.product
#print axioms Goldbach18.Seed57.Transfer.split

