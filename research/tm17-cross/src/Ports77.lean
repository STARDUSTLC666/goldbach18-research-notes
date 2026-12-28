import Window77
/-! Explicit entrance widths on arithmetic progressions. -/
set_option autoImplicit false
namespace TM17.Recover.Flex
variable {n : ℕ} (slot : Slot) (l r : Bits) {z : Tape 17}

theorem three (lo : 6≤n) (even : n%2=0) : NoShort n 3 := by
  intro i j pi pj eq
  have hi := pi.eq_two_or_odd
  have hj := pj.two_le
  omega

theorem five (lo : 10≤n) (mod : n%6=0) : NoShort n 5 := by
  intro i j pi pj eq
  have hj := three (by omega : 6≤n) (by omega) i j pi pj eq
  have odd := pj.eq_two_or_odd
  by_contra! lt
  have : j=3 := by omega
  exact (Nat.prime_def_lt'.mp pi).2 3 (by decide) (by omega)
    (Nat.dvd_iff_mod_eq_zero.mpr (by omega))

theorem portTwo {u k : ℕ} (lo : 6≤n) (even : n%2=0) (hu : 1≤u) (eq : u+k=2)
    (h : Opening (n-2) l (code u k (false::false::r)) z) : Ready slot n l r z := by
  refine openWindow slot l r (by omega) hu (by omega) (by omega) ?_ h
  rw [eq];exact three lo even

theorem portFour {u k : ℕ} (lo : 10≤n) (mod : n%6=0) (hu : 1≤u) (eq : u+k=4)
    (h : Opening (n-4) l (code u k (false::false::r)) z) : Ready slot n l r z := by
  refine openWindow slot l r (by omega) hu (by omega) (by omega) ?_ h
  rw [eq];exact five lo mod

theorem portZero (lo : 10≤n) (mod : n%6=4)
    (h : Opening n l (zero 4 r) z) : Ready slot n l r z := by
  have bad : ¬(n-1).Prime := by
    intro hp
    exact (Nat.prime_def_lt'.mp hp).2 3 (by decide) (by omega)
      (Nat.dvd_iff_mod_eq_zero.mpr (by omega))
  exact admitEmpty slot l r (k:=0) (by omega) (by decide) rfl bad
    (fun _ _ _ pj _ => pj.two_le) h

end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.portTwo
#print axioms TM17.Recover.Flex.portFour
#print axioms TM17.Recover.Flex.portZero

