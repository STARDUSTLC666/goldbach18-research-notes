import BootStretch58
import SeedAP56
import SeedOuter56
/-! An obstruction independent of all control protocols. Repeated
unary transits are compatible with inserting any multiple of k!. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Strip58
open Seed55 Seed54 Seed56 Cross49
variable {k n p q a b r : ℕ} {M : Machine k} {o z : Fin k} {l h : ℤ}
  {x y : A k}

lemma Dry.trim (g : Dry M l h x y n) : Dry M (l+1) h x y n := by
  induction g with
  | stop a => exact .stop (fun i u v => a i (by omega) v)
  | next c e _ ih => exact .next (fun i u v => c i (by omega) v) e ih

lemma contents (b : Seed55.view x=pair o p q) (i : ℤ) :
    x.tape i = decide ((0 ≤ i-x.p ∧ i-x.p ≤ p) ∨
      (↑p+2 ≤ i-x.p ∧ i-x.p ≤ (p:ℤ)+q+2)) := by
  simpa only [Seed55.view,pair,sub_add_cancel] using
    congrFun (congrArg Prod.snd b) (i-x.p)

lemma frontPair (b : Seed55.view x=pair o p q)
    (u : x.p ≤ h) (v : h ≤ x.p+p) (D : ℕ) :
    Seed55.view (expand h D x) = pair o (p+D) q := by
  refine Prod.ext (show x.q=o from congrArg Prod.fst b) ?_
  funext i
  simp only [Seed55.view,expand,moved,bias,ite_eq_left u,add_zero,spread,
    contents b,pair]
  apply Bool.eq_iff_iff.mpr
  split_ifs <;> simp <;> omega

lemma backPair (b : Seed55.view x=pair o p q)
    (u : x.p+p+2 ≤ h) (v : h ≤ x.p+p+q+2) (D : ℕ) :
    Seed55.view (expand h D x) = pair o p (q+D) := by
  have le : x.p ≤ h := by omega
  refine Prod.ext (show x.q=o from congrArg Prod.fst b) ?_
  funext i
  simp only [Seed55.view,expand,moved,bias,ite_eq_left le,add_zero,spread,
    contents b,pair]
  apply Bool.eq_iff_iff.mpr
  split_ifs <;> simp <;> omega

/-- A protected interval of k+1 cells in the original second block
gives a whole progression with one fixed choice of target block. -/
theorem families (src : Seed55.view x=pair o p q) (dst : Seed55.view y=pair o a b)
    (u : x.p+p+2 ≤ l) (v : h ≤ x.p+p+q+2)
    (wide : l+k ≤ h) (g : Dry M l h x y n) :
    (∀ j : ℕ, ∃ t, run M (pair o p (q+k.factorial*j)) t =
      some (pair o (a+k.factorial*j) b)) ∨ Family M o p q a b k.factorial := by
  have lo : l ≤ h := by omega
  have e := g.last l le_rfl lo
  have d := g.last h lo le_rfl
  rw [contents dst,decide_eq_true_eq] at e d
  have step (j : ℕ) : ∃ t, run M (pair o p (q+k.factorial*j)) t =
      some (Seed55.view (expand h (k.factorial*j) y)) := by
    have z := extend (show l+1+k ≤ h+1 by omega)
      (D:=k.factorial*j)
      (fun i e f => dvd_mul_of_dvd_left (Nat.dvd_factorial e f) j)
      g.trim (Or.inl (by omega)) (Or.inl (by omega))
    rwa [backPair src (by omega) v] at z
  rcases d with d|d
  · left
    intro j
    have z := step j
    rwa [frontPair dst (by omega) (by omega)] at z
  right
  intro j
  have z := step j
  rwa [backPair dst (by omega) (by omega)] at z

theorem mustWriteRise (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (rise : p+q < a+b)
    (src : Seed55.view x=pair o p q) (dst : Seed55.view y=pair o a b)
    (u : x.p+p+2 ≤ l) (v : h ≤ x.p+p+q+2)
    (wide : l+k ≤ h) (g : Dry M l h x y n) : False := by
  obtain ⟨j,_,quiet⟩ := large_quiet (p:=p) hq (Nat.factorial_pos k) 0
  obtain ⟨t,tape⟩ := terminal valid quiet hp (by omega)
  rcases families src dst u v wide g with front|back
  · obtain ⟨_,w⟩ := front j
    obtain ⟨_,_,r⟩ := after (valid.stops _) tape w
    obtain ⟨_,eq⟩ := finish valid _ _ (by omega) hb r (valid.stops _)
    have := Unit51.length_eq eq
    omega
  obtain ⟨_,w⟩ := back j
  obtain ⟨_,_,r⟩ := after (valid.stops _) tape w
  obtain ⟨_,eq⟩ := finish valid _ _ ha (by omega) r (valid.stops _)
  have := Unit51.length_eq eq
  omega

/-- On a descent, even one skipped prime index with a sufficiently
rough complement forces the same physical writing requirement. -/
theorem mustWriteDrop (valid : Valid M o z)
    (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (sum : p+q=a+b) (lo : a < r) (hi : r ≤ p) (pr : r.Prime)
    (rough : k < (p+q-r).minFac)
    (src : Seed55.view x=pair o p q) (dst : Seed55.view y=pair o a b)
    (u : x.p+p+2 ≤ l) (v : h ≤ x.p+p+q+2)
    (wide : l+k ≤ h) (g : Dry M l h x y n) : False := by
  rcases families src dst u v wide g with front|back
  · exact no_front valid hp hq hb sum (Nat.factorial_pos k) front
  apply back.common valid hp hq ha hb sum (Nat.factorial_pos k) lo hi pr
  apply Nat.coprime_of_dvd
  intro t prime left right
  have := Nat.minFac_le_of_dvd prime.two_le left
  have := prime.dvd_factorial.mp right
  omega
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.families
#print axioms Goldbach18.Strip58.mustWriteRise
#print axioms Goldbach18.Strip58.mustWriteDrop
