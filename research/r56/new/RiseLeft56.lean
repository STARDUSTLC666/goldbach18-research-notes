import RiseExit56
import SeedRepeat56
/-! The other block is also incompressible for odd input totals.
When the total is even, an odd repeat distance can be ruled out. -/
set_option autoImplicit false
set_option maxHeartbeats 3100000
namespace Goldbach18.Rise56
open Seed56 Seed54 Seed55 Cross49
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s d : ℕ} {c : Zone} {i j : ℤ}

theorem quiet_odd (hp : 1≤p) (hq : 2≤q) (odd : (p+q)%2=1)
    (np : ¬(p+q-2).Prime) : Quiet p q := by
  intro m h g h'
  have t := g.two_le
  rcases g.eq_two_or_odd with e|e
  · subst m;exact np h'
  rcases h'.eq_two_or_odd with u|u
  · rw [show p+q-2=m by omega] at np;exact np g
  omega

theorem left_silence (hp : 2≤p) (hq : 2≤q) (odd : (p+q)%2=1)
    {N : ℕ} (hn : p+q≤N) : Quiet (p+N.factorial) q := by
  have u := Nat.factorial_pos N
  have v : 2 ∣ N.factorial := Nat.dvd_factorial (by decide) (by omega)
  apply quiet_odd (by omega) hq (by omega)
  intro h
  have g : p+q-2 ∣ p+N.factorial+q-2 := by
    rw [show p+N.factorial+q-2=p+q-2+N.factorial by omega]
    exact dvd_add (dvd_refl _) (Nat.dvd_factorial (by omega) (by omega))
  rcases (Nat.dvd_prime h).mp g with w|w <;> omega

def Left (M : Machine k) (o : Fin k) (p q r s d : ℕ) (c : Zone) :=
  ∀ u : ℕ, ∃ t, run M (pair o (p+d*u) q) t=
      some (pair o (r+front c (d*u)) (s+back c (d*u)))

theorem Left.force (h : Left M o p q r s d c) (v : Valid M o z)
    (hp : 2≤p) (hq : 2≤q) (hd : 0<d) (odd : (p+q)%2=1) (N : ℕ) (hn : p+q+d≤N) :
    ∃ t, run M (pair o (r+front c N.factorial) (s+back c N.factorial)) t =
      some (output z (p+N.factorial+q)) := by
  obtain ⟨j,hj⟩ := Nat.dvd_factorial hd (show d≤N by omega)
  obtain ⟨t,f⟩ := h j
  rw [←hj] at f
  obtain ⟨n,g⟩ := terminal v (left_silence hp hq odd (show p+q≤N by omega)) (by omega) hq
  obtain ⟨t,_,w⟩ := after (v.stops _) g f
  exact ⟨t,w⟩

theorem Left.forbid (h : Left M o p q r s d c) (v : Valid M o z)
    (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s) (hd : 0<d)
    (odd : (p+q)%2=1) (large : p+q<r+s) : False := by
  let N := p+q+d
  obtain ⟨_,u⟩ := h.force v hp hq hd odd N le_rfl
  by_cases change : c=.front ∨ c=.back
  · obtain ⟨w,e⟩ := finish v _ _ (by omega) (by omega) u (v.stops _)
    have f := Unit51.length_eq e
    rcases change with rfl|rfl <;> simp only [front,back,reduceCtorEq,↓reduceIte] at f <;> omega
  push Not at change
  obtain ⟨_,w⟩ := h.force v hp hq hd odd (N+1) (by unfold N;omega)
  simp only [front,back,ite_eq_right change.1,ite_eq_right change.2,Nat.add_zero] at u w
  have e := (same v u w).2
  have b : N.factorial < (N+1).factorial := by
    rw [Nat.factorial_succ]
    have := Nat.factorial_pos N
    have : 1≤N := by unfold N;omega
    nlinarith
  omega

theorem Left.parity (h : Left M o p q r s d c) (v : Valid M o z)
    (hp : 2≤p) (hq : 2≤q) (hr : 1 ≤ r) (hs : 2 ≤ s) (hd : 0<d)
    (large : p+q<r+s) : (p+q)%2=0 ∧ d%2=0 := by
  have even : (p+q)%2=0 := by
    by_contra w;exact h.forbid v hp hq hr hs hd (by omega) large
  refine ⟨even,?_⟩
  by_contra w
  by_cases change : c=.front ∨ c=.back
  · have h' : Left M o (p+d) q (r+front c d) (s+back c d) d c := by
      intro a
      have u := h (a+1)
      cases c <;> simpa only [front,back,reduceCtorEq,↓reduceIte,Nat.mul_succ,
        Nat.add_zero,←Nat.add_assoc, Nat.add_right_comm _ d (d*a)] using u
    refine h'.forbid v (by omega) hq (by omega) (by omega) hd (by omega) ?_
    rcases change with rfl|rfl <;> simp [front,back] <;> omega
  push Not at change
  have h' : Left M o (p+d) q r s d c := by
    intro a
    have u := h (a+1)
    rw [Nat.mul_succ,Nat.add_comm (d*a),←Nat.add_assoc] at u
    simpa [front,back,change.1,change.2] using u
  have odd : (p+d+q)%2=1 := by omega
  let N := p+d+q+d
  obtain ⟨_,u⟩ := h'.force v (by omega) hq hd odd N le_rfl
  obtain ⟨_,g⟩ := h'.force v (by omega) hq hd odd (N+1) (by unfold N;omega)
  simp only [front,back,ite_eq_right change.1,ite_eq_right change.2,Nat.add_zero] at u g
  have e := (same v u g).2
  have b : N.factorial < (N+1).factorial := by
    rw [Nat.factorial_succ]
    have := Nat.factorial_pos N
    have : 1≤N := by unfold N;omega
    nlinarith
  omega

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.left_silence
#print axioms Goldbach18.Rise56.Left.forbid
#print axioms Goldbach18.Rise56.Left.parity
