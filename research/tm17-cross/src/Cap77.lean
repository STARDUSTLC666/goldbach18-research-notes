import RecoverDecision
/-!
Flexible entry to the Recover17 controller. Modified from the R75 files
derived from skayla2007's submission and the earlier Cryptids project.
See NOTICE for upstream attribution. This is a local result only.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Recover.Flex
open Split (trial trialCost hit)
variable (slot : Slot) {e t d p a b : ℕ} (l r : Bits)

/-- When some nontrivial divisor is in range the trial exits at a
positive mark. It need not be the greatest proper divisor of p. -/
theorem cap (sum : e+t+2=p) (lo : 2≤d) (hi : d≤e+1) (dvd : d ∣ p) :
    ∃ i, 1≤i ∧ i≤e ∧ Go (table slot) (trialCost e t) (trial e t l r) (gate p i l r) := by
  induction e generalizing t with
  | zero => omega
  | succ e ih =>
    have h := pass slot (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found slot (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=p by omega] at out
      exact ⟨e+1,by omega,le_rfl,h.plus out⟩
    · rw [ite_eq_right edge]
      have ne : d ≠ e+2 := by
        rintro rfl
        rw [←sum] at dvd
        exact edge ((hit _ _).mp dvd)
      obtain ⟨i,li,ui,rest⟩ := ih (t:=t+1) (by omega) (by omega)
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry slot (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨i,li,by omega,(h.plus (move.plus rest)).time (by omega)⟩

/-- A left sweep accepts every cut of the merged block, including both endpoints. -/
def cCut (p a : ℕ) (x y : Bits) : Tape 17 :=
  L 2 (one (p+1-a) (false::false::x)) (one a (false::y))

/-- A partially erased suffix also suffices. -/
def pCut (p a : ℕ) (x y : Bits) : Tape 17 :=
  R 15 (zero a (true::true::false::false::x)) (one (p-1-a) (false::y))

inductive Opening (p : ℕ) (x y : Bits) : Tape 17 → Prop where
  | atC {a : ℕ} (ha : a≤p+1) : Opening p x y (cCut p a x y)
  | atD {a : ℕ} (lo : 1≤a) (hi : a≤p+1) : Opening p x y (gate p a (false::x) y)
  | atP {a : ℕ} (ha : a≤p-1) : Opening p x y (pCut p a x y)
  | atB {e t d : ℕ} (sum : e+t+2=p) (lo : 2≤d) (hi : d≤e+1) (dvd : d ∣ p) :
      Opening p x y (trial e t (false::x) y)

theorem evenB (sum : e+t+2=p) (pos : 1≤e) (even : p%2=0) :
    Opening p l r (trial e t (false::l) r) :=
  .atB sum (by decide : 2≤2) (by omega) (Nat.dvd_iff_mod_eq_zero.mpr even)

theorem cPath (hp : 4≤p) (ha : a≤p+1) :
    Go (table slot) (p+1-a+(p+1+6)) (cCut p a l r)
      (trial (p-1-2) 0 (false::l) (true::r)) := by
  have go := Go.sweepL (show act (table slot) 2 true=some (true,false,2) from rfl)
    (p+1-a) (false::false::l) (one a (false::r))
  unfold one at go
  rw [rep_add,show p+1-a+a=p+1 by omega] at go
  have out := restore slot (by omega : 4≤p+1) l r
  rw [show p+1-2=p-1 by omega] at out
  exact go.plus out

theorem pPath (hp : 4≤p) (ha : a≤p-1) :
    Go (table slot) (p-1-a+1) (pCut p a l r)
      (trial (p-1-2) 0 (false::l) (true::r)) := by
  have go := Go.sweepR (show act (table slot) 15 true=some (false,true,15) from rfl)
    (p-1-a) (zero a (true::true::false::false::l)) (false::r)
  unfold zero at go
  rw [rep_add,show p-1-a+a=p-1 by omega] at go
  refine go.plus ?_
  rw [show p-1=p-1-2+2 by omega,show p-1-2+2-2=p-1-2 by omega]
  rfl

theorem launch {z : Tape 17} (hp : 4≤p) (x : Opening p l r z) :
    Run1 (table slot) z (trial (p-1-2) 0 (false::l) (true::r)) := by
  cases x with
  | atC hi => exact Run1.ofGo (by omega) (cPath slot l r hp hi)
  | atD lo hi =>
    rename_i i
    obtain ⟨j,rfl⟩ : ∃ j,i=j+1 := ⟨i-1,by omega⟩
    have h : Go (table slot) 1 (gate p (j+1) (false::l) r) (cCut p (j+1) l r) := rfl
    exact Run1.ofGo (by omega) (h.plus (cPath slot l r hp hi))
  | atP hi => exact Run1.ofGo (by omega) (pPath slot l r hp hi)
  | atB sum lo hi dvd =>
    obtain ⟨i,li,ui,h⟩ := cap slot (false::l) r sum lo hi dvd
    have go := back slot li (by omega : i+1≤p) (false::l) r
    have out := restore slot (by omega : 4≤p+1) l r
    rw [show p+1-2=p-1 by omega] at out
    exact Run1.ofGo (by omega) ((h.plus go).plus out)
end TM17.Recover.Flex
#print axioms TM17.Recover.Flex.cap
#print axioms TM17.Recover.Flex.launch

