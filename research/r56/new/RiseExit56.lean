import SeedCuts56
/-! A family of genuine runs indexed by a progression of right-block
lengths. If the target sum increases, no such family can exist. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Rise56
open Seed56 Seed54 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s d : ℕ} {c : Zone}

def Path (M : Machine k) (o : Fin k) (p q r s d : ℕ) (c : Zone) :=
  ∀ j : ℕ, ∃ t, run M (pair o p (q+d*j)) t =
    some (pair o (r+front c (d*j)) (s+back c (d*j)))

theorem Path.force (h : Path M o p q r s d c) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (hd : 0<d) (N : ℕ) (hn : p+q+d≤N) :
    ∃ t, run M (pair o (r+front c N.factorial) (s+back c N.factorial)) t =
      some (output z (p+(q+N.factorial))) := by
  obtain ⟨j,hj⟩ := Nat.dvd_factorial hd (show d≤N by omega)
  obtain ⟨i,f⟩ := h j
  rw [←hj] at f
  obtain ⟨n,g⟩ := terminal v (silence hq (show p+q≤N by omega)) hp (by omega)
  obtain ⟨t,_,w⟩ := after (v.stops _) g f
  exact ⟨t,w⟩

theorem Path.changes (h : Path M o p q r s d c) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (hd : 0<d) : c=.front ∨ c=.back := by
  by_contra! both
  let N := p+q+d
  obtain ⟨_,u⟩ := h.force v hp hq hd N le_rfl
  obtain ⟨_,w⟩ := h.force v hp hq hd (N+1) (by unfold N;omega)
  simp only [front,back,ite_eq_right both.1,ite_eq_right both.2,Nat.add_zero] at u w
  have e := (same v u w).2
  have b : N.factorial < (N+1).factorial := by
    rw [Nat.factorial_succ]
    have := Nat.factorial_pos N
    have : 1≤N := by unfold N;omega
    nlinarith
  omega

theorem Path.restrict (h : Path M o p q r s d c) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s) (hd : 0<d) :
    ∃ w, p+q=r+s+2*w := by
  obtain ⟨t,f⟩ := h.force v hp hq hd (p+q+d) le_rfl
  obtain ⟨w,e⟩ := finish v _ _ (by omega) (by omega) f (v.stops _)
  have u := Unit51.length_eq e
  refine ⟨w,?_⟩
  rcases h.changes v hp hq hd with rfl|rfl <;>
    simp only [front,back,reduceCtorEq,↓reduceIte] at u <;> omega

theorem forbid (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (hd : 0<d) (large : p+q<r+s) : ¬Path M o p q r s d c := by
  intro h
  obtain ⟨w,e⟩ := h.restrict v hp hq hr hs hd
  omega

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.Path.force
#print axioms Goldbach18.Rise56.Path.changes
#print axioms Goldbach18.Rise56.Path.restrict
#print axioms Goldbach18.Rise56.forbid
