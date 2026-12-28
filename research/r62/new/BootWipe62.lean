import BootExclusive57
/-! Erase the full tail, compute parity on the outward scan, then
restore all cells. Turnaround state I is shared by both small exceptions. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 3000000
namespace Goldbach18.Port56.Wipe62
open Wheel57 (sieve)

def rows : Plug
  | 6 => (some (false,false,8),some (false,true,7))
  | 7 => (some (false,false,10),some (false,true,6))
  | 8 => (some (true,false,8),some (true,true,15))
  | 10 => (some (true,false,11),some (true,true,13))
  | 11 => (some (true,false,12),some (true,true,8))
  | 12 => (some (true,false,10),some (true,true,13))
  | 13 => (some (false,true,14),some (true,true,13))
  | _ => (none,none)

abbrev tm := board rows
def parity (j : ℕ) : Fin 18 := if j%2=0 then 6 else 7
def tri (j : ℕ) : Fin 18 := if j%3=0 then 10 else if j%3=1 then 11 else 12

theorem wipe (n i : ℕ) (l r : Bits) :
    Go tm n (R (parity i) l (one n r))
      (R (parity (i+n)) (zero n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have h : act tm (parity i) true=some (false,true,parity (i+1)) := by
      unfold parity
      split_ifs <;> first | rfl | omega
    have v := (Go.stepR h l (one n r)).plus (ih (i+1) (false::l))
    unfold zero at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

theorem fill (n i : ℕ) (l r : Bits) :
    Go tm n (L (tri i) (zero n l) r)
      (L (tri (i+n)) l (one n r)) := by
  induction n generalizing i r with
  | zero => rfl
  | succ n ih =>
    have h : act tm (tri i) false=some (true,false,tri (i+1)) := by
      unfold tri
      split_ifs <;> first | rfl | omega
    have v := (Go.stepL h (zero n l) r).plus (ih (i+1) (true::r))
    unfold one at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

def front (l : Bits) := one 3 (false::l)
def mark (n : ℕ) : Fin 18 := if n%2=0 then 8 else tri n

theorem blanked (n : ℕ) (l r : Bits) :
    Go tm n (start n l r) (R (parity n) (zero n (front l)) (false::r)) :=
  by
    have g := wipe n 0 (front l) (false::r)
    rw [Nat.zero_add] at g
    exact g

theorem restored (n : ℕ) (l r : Bits) :
    Go tm (n+1+n) (start n l r)
      (L (mark n) (front l) (one n (false::r))) := by
  have a := blanked n l r
  unfold mark
  by_cases h : n%2=0
  · rw [parity,ite_eq_left h] at a
    rw [ite_eq_left h]
    have b := Go.stepL (show act tm 6 false=some (false,false,8) from rfl)
      (zero n (front l)) r
    have c := Go.sweepL (show act tm 8 false=some (true,false,8) from rfl)
      n (front l) (false::r)
    exact (a.plus b).plus c
  rw [parity,ite_eq_right h] at a
  rw [ite_eq_right h]
  have b := Go.stepL (show act tm 7 false=some (false,false,10) from rfl)
    (zero n (front l)) r
  have c := fill n 0 (front l) (false::r)
  rw [Nat.zero_add] at c
  exact (a.plus b).plus c

theorem rejectsEven (n : ℕ) (l r : Bits) (h : (n+1)%2=0) :
    Go tm (2*(n+1)+7) (start (n+1) l r) (bad (n+1) l r) := by
  have v := restored (n+1) l r
  rw [mark,ite_eq_left h] at v
  have x : Go tm 6 (L 8 (front l) (one (n+1) (false::r))) (bad (n+1) l r) := rfl
  exact (v.plus x).time (by omega)

theorem rejectsThree (n : ℕ) (l r : Bits) (h : (n+2)%2≠0) (g : (n+2)%3=1) :
    Go tm (2*(n+2)+9) (start (n+2) l r) (bad (n+2) l r) := by
  have v := restored (n+2) l r
  rw [mark,ite_eq_right h,tri,g] at v
  have x : Go tm 8 (L 11 (front l) (one (n+2) (false::r))) (bad (n+2) l r) := rfl
  exact (v.plus x).time (by omega)

theorem timed (n : ℕ) (l r : Bits) (h : sieve (n+2)) :
    Go tm (3*n+3) (start n l r) (good n l r) := by
  by_cases e : n=0
  · subst n; rfl
  by_cases o : n=1
  · subst n; rfl
  unfold sieve at h
  have v := restored n l r
  have a : act tm (mark n) true=some (true,true,13) := by
    unfold mark tri
    split_ifs <;> first | rfl | omega
  have b := Go.stepR a (one 2 (false::l)) (one n (false::r))
  have c := Go.sweepR (show act tm 13 true=some (true,true,13) from rfl)
    n (front l) (false::r)
  have d := Go.stepR (show act tm 13 false=some (false,true,14) from rfl)
    (one n (front l)) r
  have t := (((v.plus b).plus c).plus d)
  unfold front one at t
  rw [rep_add] at t
  exact t.time (by omega)

theorem works : Test rows sieve where
  yes n l r h := Run.ofGo (timed n l r h)
  no n l r h := by
    unfold sieve at h
    by_cases u : n%2=0
    · cases n with
      | zero => omega
      | succ n => exact Run.ofGo (rejectsEven n l r u)
    obtain ⟨m,rfl⟩ : ∃ m,n=m+2 := ⟨n-2,by omega⟩
    exact Run.ofGo (rejectsThree m l r u (by omega))

end Goldbach18.Port56.Wipe62
#print axioms Goldbach18.Port56.Wipe62.blanked
#print axioms Goldbach18.Port56.Wipe62.restored
#print axioms Goldbach18.Port56.Wipe62.timed
#print axioms Goldbach18.Port56.Wipe62.works
