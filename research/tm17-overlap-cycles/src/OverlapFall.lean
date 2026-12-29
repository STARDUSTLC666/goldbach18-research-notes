import OverlapEdge
/-! An invariant excludes the p=2 exit on every unsuccessful standard
row. Only p=3 can terminate the bounded selector on such a row. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Overlap
variable {p q f n : ℕ}

def Lane (p : ℕ) := p=3 ∨ p=4 ∨ 7≤p

theorem Lane.left (h : Lane p) (bad : ¬p.Prime) : Lane (p-1) := by
  have ne3 : p≠3 := fun e => bad (e.symm ▸ (by decide : Nat.Prime 3))
  have ne7 : p≠7 := fun e => bad (e.symm ▸ (by decide : Nat.Prime 7))
  unfold Lane at *
  omega

theorem Lane.right (h : Lane p) (pr : p.Prime) (ne : p≠3) : 7≤p ∧ Lane (p-3) := by
  have ne4 : p≠4 := fun e => (by decide : ¬Nat.Prime 4) (e ▸ pr)
  have ne8 : p≠8 := fun e => (by decide : ¬Nat.Prime 8) (e ▸ pr)
  have ne9 : p≠9 := fun e => (by decide : ¬Nat.Prime 9) (e ▸ pr)
  unfold Lane at *
  omega

theorem toThree (h : can f p q=false) (lane : Lane p)
    (hq : 3≤q) (fuel : p≤f) (l r : Bits) :
    ¬(p+q-3).Prime ∧ ∃ t, Go board t (pair p q l r) (pair 3 (p+q-3) l r) := by
  induction f generalizing p q with
  | zero => unfold Lane at lane;omega
  | succ f ih =>
    rw [can] at h
    by_cases pr : p.Prime
    · rw [ite_eq_left pr] at h
      by_cases ok : q.Prime
      · rw [ite_eq_left ok] at h
        contradiction
      rw [ite_eq_right ok] at h
      by_cases eq : p=3
      · subst p
        rw [show 3+q-3=q by omega]
        exact ⟨ok,0,rfl⟩
      obtain ⟨big,hl⟩ := lane.right pr eq
      have le : 5≤p := by omega
      rw [decide_eq_true le,Bool.true_and] at h
      obtain ⟨np,t,g⟩ := ih h hl (by omega) (by omega)
      rw [show p-3+(q+3)=p+q by omega] at np g
      exact ⟨np,_,(rightComposite le pr (by omega : 2≤q) ok l r).plus g⟩
    rw [ite_eq_right pr] at h
    have le : 3≤p := by unfold Lane at lane;omega
    rw [decide_eq_true le,Bool.true_and] at h
    obtain ⟨np,t,g⟩ := ih h (lane.left pr) (by omega) (by omega)
    rw [show p-1+(q+1)=p+q by omega] at np g
    exact ⟨np,_,(leftComposite le pr (by omega : 2≤q) l r).plus g⟩

theorem failRow (hn : 6≤n) (he : 2∣n) (h : ready n=false) (l r : Bits) :
    ∃ t, Go board t (row n l r) (anchor n l r) := by
  have ne6 : n≠6 := by intro eq;subst n;contradiction
  have ne8 : n≠8 := by intro eq;subst n;contradiction
  have lane : Lane (n-3) := .inr (.inr (by omega))
  obtain ⟨np,t,g⟩ := toThree (f:=n) (q:=3) h lane (by decide) (by omega) l r
  rw [show n-3+3=n by omega] at np g
  have f := edgeThree (by omega : 2≤n-3) np (by omega) l r
  rw [show 3+(n-3)=n by omega] at f
  exact ⟨_,g.plus f⟩

theorem failCycle (hn : 6≤n) (he : 2∣n) (h : ready n=false) (l r : Bits) :
    ∃ t, Go board t (row n l r) (anchor n l r) ∧
      Go board (period n) (anchor n l r) (anchor n l r) := by
  obtain ⟨t,g⟩ := failRow hn he h l r
  exact ⟨t,g,circuit (by omega) he l r⟩

end TM17.Overlap
#print axioms TM17.Overlap.toThree
#print axioms TM17.Overlap.failRow
#print axioms TM17.Overlap.failCycle
