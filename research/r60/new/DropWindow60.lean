import DriftFour59
/-! A clean window in a numerical descent can be lengthened by
any simultaneous multiple of the actual cycle displacements. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace Goldbach18.Drop60
open Seed55 Seed54 Seed56 Cross49 Strip58 Port56 Drift59
variable {k c n p q a b r D : ℕ} {M : Machine k} {o z : Fin k}
  {f : ℕ → A k} {l h : ℤ}

theorem mult (ok : Compatible M D) (j : ℕ) : Compatible M (D*j) :=
  fun _ ht => dvd_mul_of_dvd_left (ok _ ht) j

theorem families (room : Room M c) (ok : Compatible M D)
    (tr : Trace M o p q a b n f)
    (start : (p:ℤ)+2 ≤ l) (last : h ≤ (p:ℤ)+q+2)
    (wide : l+c ≤ h) (ne : (f n).p ≠ l)
    (dry : Dry M l h (f 0) (f n) n) :
    (∀ j : ℕ, ∃ t, run M (pair o p (q+D*j)) t =
      some (pair o (a+D*j) b)) ∨ Family M o p q a b D := by
  have e := dry.last l le_rfl (by omega)
  have d := dry.last h (by omega) le_rfl
  rw [contents tr.dst,decide_eq_true_eq] at e d
  have step (j : ℕ) : ∃ t, run M (pair o p (q+D*j)) t =
      some (Seed55.view (expand h (D*j) (f n))) := by
    have v := Compatible.extend room wide (mult ok j) dry
      (Or.inl (by rw [tr.start];omega)) (Or.inl (by omega))
    rwa [backPair tr.src (by rw [tr.start];omega) (by rw [tr.start];omega)] at v
  rcases d with d|d
  · left
    intro j
    have v := step j
    rwa [frontPair tr.dst (by omega) (by omega)] at v
  right
  intro j
  have v := step j
  rwa [backPair tr.dst (by omega) (by omega)] at v

def Cut (f : ℕ → A k) (n : ℕ) (l h : ℤ) : Prop :=
  ∃ i, i < n ∧ l ≤ (f i).p ∧ (f i).p ≤ h ∧ erase f i

lemma dry_of_no_cut (tr : Trace M o p q a b n f)
    (start : (p:ℤ)+2 ≤ l) (last : h ≤ (p:ℤ)+q+2)
    (intact : ¬ Cut f n l h) : Dry M l h (f 0) (f n) n := by
  apply still tr.path
  · intro x lo hi
    rw [contents tr.src,tr.start,decide_eq_true_eq]
    omega
  exact fun i x y z e => intact ⟨i,x,y,z,e⟩

theorem descent (room : Room M c) (ok : Compatible M D) (hd : 0 < D)
    (v : Valid M o z) (hp : 1 ≤ p) (hq : 2 ≤ q) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (same : p+q=a+b) (lo : a < r) (hi : r ≤ p) (prime : r.Prime)
    (cop : (p+q-r).Coprime D) (tr : Trace M o p q a b n f)
    (start : (p:ℤ)+2 ≤ l) (last : h ≤ (p:ℤ)+q+2)
    (wide : l+c ≤ h) (ne : (f n).p ≠ l) : Cut f n l h := by
  by_contra intact
  rcases families room ok tr start last wide ne (dry_of_no_cut tr start last intact)
    with left|right
  · exact no_front v hp hq hb same hd left
  exact right.common v hp hq ha hb same hd lo hi prime cop

theorem ordinary (room : Room M c) (ok : Compatible M D) (hd : 0 < D)
    (v : Valid M o z) (hp : p.Prime) (hq : 2 ≤ q) (bad : ¬q.Prime)
    (cop : q.Coprime D) : Writes M o p q (p-1) (q+1) (q/(c+1)) := by
  have := hp.two_le
  refine ⟨(v.updates p q hp.two_le hq).2 (fun h => bad h.2),?_⟩
  intro n f tr
  apply packWindows
  intro l start last ne
  exact descent room ok hd v (by omega) hq (by omega) (by omega) (by omega)
    (by omega) le_rfl hp (by rwa [show p+q-p=q by omega]) tr start last (by omega) ne

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.families
#print axioms Goldbach18.Drop60.descent
#print axioms Goldbach18.Drop60.ordinary
