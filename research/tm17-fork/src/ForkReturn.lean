import ForkSignal
/-! A 17-state implementation of the new right-composite return.
J0 is free. The left-composite branch is analyzed separately. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Fork
open Split (trial testTime mark)

def ports (j : Slot) : Ports :=
  ⟨true,some (false,true,9),j,some (true,false,16),some (true,true,12),
    some (false,true,16),some (false,false,2),some (true,false,15),some (false,true,14)⟩
abbrev board (j : Slot) := table (ports j)
def pre (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def word (q : ℕ) (r : Bits) := one (q+1) (false::r)
def entry (p q : ℕ) (l r : Bits) := trial (p-2) 0 (false::l) (word q r)
def outlet (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 9 (false::one (q+6+1) (false::pre p l)) (false::r)

variable (j : Slot) (l r : Bits) {p q n : ℕ}

theorem pack (lo : 2≤n) :
    Go (board j) (n+6) (cut n (false::l) r) (trial (n-2) 0 (false::l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i, n=i+2 := ⟨n-2,by omega⟩
  let x := true::true::false::false::l
  have head : Go (board j) 7 (cut (i+2) (false::l) r) (R 1 x (one (i+1) (false::r))) := by rfl
  have sweep := Go.sweepR (show act (board j) 1 true=some (false,true,1) from rfl)
    (i+1) x (false::r)
  rw [Nat.add_sub_cancel]
  exact (head.plus sweep).time (by omega)

theorem shift (lo : 3≤p) (q : ℕ) :
    Go (board j) (2*p+9) (cut q (pre p l) r) (entry (p-1) (q+1) l r) := by
  let y := false::word (q+1) r
  have head : Go (board j) 4 (cut q (pre p l) r) (L 2 (one p (false::false::l)) y) := by rfl
  have sweep := Go.sweepL (show act (board j) 2 true=some (true,false,2) from rfl)
    p (false::false::l) y
  have finish := pack j l (word (q+1) r) (by omega : 2≤p-1)
  unfold cut at finish
  rw [show p-1+1=p by omega] at finish
  exact ((head.plus sweep).plus finish).time (by omega)

theorem forward (hp : p.Prime) (hq : 2≤q) :
    Go (board j) (testTime p+(q+2)) (entry p q l r) (right q (pre p l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i, q=i+2 := ⟨q-2,by omega⟩
  let x := true::true::false::pre p l
  have first := primeTest (ports j) hp (false::l) (word (i+2) r)
  have mid : Go (board j) 3 (R 3 (pre p l) (false::word (i+2) r))
      (R 1 x (one (i+1) (false::r))) := by rfl
  have sweep := Go.sweepR (show act (board j) 1 true=some (false,true,1) from rfl)
    (i+1) x (false::r)
  unfold right
  rw [Nat.add_sub_cancel]
  exact (first.plus ((mid.plus sweep).time (by omega)))

def retTime (p q : ℕ) := testTime p+(q+2)+testTime q+(q+2-mark q+2)+(2*p+9)

theorem rightReturn (hp : p.Prime) (lo : 3≤p) (hq : 3≤q)
    (odd : q%2=1) (bad : ¬q.Prime) :
    Go (board j) (retTime p q) (entry p q l r) (entry (p-1) (q+1) l r) := by
  have f := forward j l r hp (by omega : 2≤q)
  obtain ⟨m,g⟩ := check (ports j) (by omega : 2≤q) (pre p l) r
  have back := backPeek (ports j) (pre p l) r rfl (markerLarge odd bad m) m.proper.le
  exact ((f.plus g).plus back).plus (shift j l r lo q)

theorem primeOutlet (hp : p.Prime) (hq : q.Prime) (odd : q%2=1) :
    Run1 (board j) (entry p q l (zero 7 r)) (outlet p q l r) := by
  have lo := hq.two_le
  have f := forward j l (zero 7 r) hp lo
  have a := separate (ports j) (pre p l) (false::r) rfl (by omega : 3≤q) odd
  have last : Go (board j) 1 (endCut (q+6) (pre p l) (false::r)) (outlet p q l r) := rfl
  exact (Run.ofGo f).trans_run1 ((a.1 hq).trans_run (Run.ofGo last))

/-- The changed controller still has a defect on a composite left
operand with a marker of length at least two. -/
theorem stuck (lo : 2≤p) (big : 2≤mark p) (q : ℕ) :
    Run1 (board j) (entry p q l r) (entry p q l r) := by
  obtain ⟨m,g⟩ := check (ports j) lo (false::l) (word q r)
  have b := backPeek (ports j) (false::l) (word q r) rfl big m.proper.le
  exact Run1.ofGo (by omega) ((g.plus b).plus (pack j l (word q r) lo))
end TM17.Fork
#print axioms TM17.Fork.shift
#print axioms TM17.Fork.rightReturn
#print axioms TM17.Fork.primeOutlet
#print axioms TM17.Fork.stuck

