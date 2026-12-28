import ForkReturn
/-! A universal limitation of this implementation, including the
concrete checkpoint first encountered on the Refill17 trajectory. -/
set_option autoImplicit false
namespace TM17.Fork
open Split (mark)
variable (j : Slot) (l r : Bits) {p q : ℕ}

theorem evenMarker (lo : 6≤p) (even : p%2=0) : 2≤mark p := by
  obtain ⟨m,_⟩ := check (ports none) (by omega : 2≤p) [] []
  by_contra! small
  apply m.maximal (p/2) (by omega) (by omega)
  exact ⟨2,by omega⟩

theorem afterReturn (hp : p.Prime) (lo : 7≤p) (hq : 3≤q)
    (odd : q%2=1) (bad : ¬q.Prime) :
    Go (board j) (retTime p q) (entry p q l r) (entry (p-1) (q+1) l r) ∧
    Run1 (board j) (entry (p-1) (q+1) l r) (entry (p-1) (q+1) l r) := by
  have := hp.eq_two_or_odd
  exact ⟨rightReturn j l r hp (by omega) hq odd bad,
    stuck j l r (by omega) (evenMarker (by omega) (by omega)) _⟩

theorem row148 :
    Go (board j) (retTime 139 9) (entry 139 9 l r) (entry 138 10 l r) ∧
    Run1 (board j) (entry 138 10 l r) (entry 138 10 l r) :=
  afterReturn j l r (by decide : Nat.Prime 139) (by decide)
    (by decide : 3≤9) (by decide) (by decide)

end TM17.Fork
#print axioms TM17.Fork.afterReturn
#print axioms TM17.Fork.row148

