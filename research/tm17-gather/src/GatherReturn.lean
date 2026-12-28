import GatherLift
/-! Two rejections give the same in-row decrease. Both positive tests
leave via E0. All assertions allow an arbitrary E0 instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Gather
open Split (trial testTime mark)

def pre (p : ℕ) (l : Bits) := one (p+1) (false::false::l)
def word (q : ℕ) (r : Bits) := one (q+1) (false::r)
def entry (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::l)) (false::word q r)
def outlet (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 4 (false::false::one (q+6+1) (false::pre p l)) (false::r)

variable (o : Slot) (l r : Bits) {p q n : ℕ}

theorem asTrial (lo : 2≤p) (q : ℕ) :
    entry p q l r=trial (p-2) 0 (false::l) (word q r) := by
  unfold entry trial
  rw [show p-1=p-2+1 by omega]
  rfl

/-- Repack a contiguous block, shifting a single cell into the right operand.
The case p=2 produces the terminal input p=1. -/
theorem pack (lo : 2≤p) (q : ℕ) :
    Go (table o) (p+7) (cut p (false::l) (word q r)) (entry (p-1) (q+1) l r) := by
  obtain ⟨i,rfl⟩ : ∃ i, p=i+2 := ⟨p-2,by omega⟩
  let x := true::true::false::false::l
  have h : Go (table o) 7 (cut (i+2) (false::l) (word q r))
      (R 15 x (one (i+1) (false::word q r))) := rfl
  have g := Go.sweepR (show act (table o) 15 true=some (false,true,15) from rfl)
    (i+1) x (false::word q r)
  have t : Go (table o) 1 (R 15 (zero (i+1) x) (false::word q r))
      (entry (i+2-1) (q+1) l r) := rfl
  exact ((h.plus g).plus t).time (by omega)

theorem cross (p q : ℕ) :
    Go (table o) (p+4) (cut q (pre p l) r) (cut p (false::l) (word q r)) := by
  have h : Go (table o) 3 (cut q (pre p l) r)
      (L 2 (pre p l) (false::word q r)) := rfl
  have g := Go.sweepL (show act (table o) 2 true=some (true,false,2) from rfl)
    (p+1) (false::false::l) (false::word q r)
  exact (h.plus g).time (by omega)

theorem fourCase (p q : ℕ) :
    Go (table o) (p+5) (gate p 1 (false::l) (word q r)) (cut p (false::l) (word q r)) := by
  have h : Go (table o) 3 (endCut p (false::l) (word q r))
      (L 2 (pre p l) (false::word q r)) := rfl
  have g := Go.sweepL (show act (table o) 2 true=some (true,false,2) from rfl)
    (p+1) (false::false::l) (false::word q r)
  exact (((tip o _ _ p).plus h).plus g).time (by omega)

def leftTime (p : ℕ) :=
  testTime p+(if mark p=1 then p+5 else p+2-mark p+2)+(p+7)

theorem leftReturn (lo : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    Go (table o) (leftTime p) (entry p q l r) (entry (p-1) (q+1) l r) := by
  rw [asTrial l r lo]
  obtain ⟨m,h⟩ := check o lo (false::l) (word q r)
  have pos := Nat.one_le_iff_ne_zero.mpr fun e => bad (m.zero.mp e)
  unfold leftTime
  split
  · next e =>
    rw [e] at h
    exact (h.plus (fourCase o l r _ _)).plus (pack o l r lo q)
  exact (h.plus (backPeek o _ _ (by omega) m.proper.le)).plus (pack o l r lo q)

theorem forward (hp : p.Prime) (hq : 2≤q) :
    Go (table o) (testTime p+(q+2)) (entry p q l r) (right q (pre p l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+2 := ⟨q-2,by omega⟩
  rw [asTrial l r hp.two_le]
  let x := true::true::false::pre p l
  have first := primeTest o hp (false::l) (word (i+2) r)
  have mid : Go (table o) 3 (R 3 (pre p l) (false::word (i+2) r))
      (R 1 x (one (i+1) (false::r))) := rfl
  have sweep := Go.sweepR (show act (table o) 1 true=some (false,true,1) from rfl)
    (i+1) x (false::r)
  unfold right
  rw [Nat.add_sub_cancel]
  exact (first.plus ((mid.plus sweep).time (by omega)))

def rightTime (p q : ℕ) :=
  testTime p+(q+2)+testTime q+(q+2-mark q+2)+(p+4)+(p+7)

theorem rightReturn (hp : p.Prime) (hq : 2≤q) (ne : q≠4) (bad : ¬q.Prime) :
    Go (table o) (rightTime p q) (entry p q l r) (entry (p-1) (q+1) l r) := by
  have f := forward o l r hp hq
  obtain ⟨m,g⟩ := check o hq (pre p l) r
  have big : 2≤mark q := by
    by_cases odd : q%2=1
    · exact markerLarge odd bad m
    have nt : q≠2 := fun e => bad (e.symm ▸ Nat.prime_two)
    by_contra! small
    apply m.maximal (q/2) (by omega) (by omega)
    exact ⟨2,by omega⟩
  have b := backPeek o (pre p l) r big m.proper.le
  exact ((((f.plus g).plus b).plus (cross o l r p q)).plus (pack o l r hp.two_le q))

theorem primeOutlet (hp : p.Prime) (hq : q.Prime) (odd : q%2=1) :
    Run1 (table o) (entry p q l (zero 8 r)) (outlet p q l r) := by
  have lo := hq.two_le
  have f := forward o l (zero 8 r) hp lo
  have a := separate o (pre p l) (zero 2 r) (by omega : 3≤q) odd
  have last : Go (table o) 2 (endCut (q+6) (pre p l) (zero 2 r)) (outlet p q l r) := rfl
  exact (Run.ofGo f).trans_run1 ((a.1 hq).trans_run (Run.ofGo last))

theorem edge (q : ℕ) : Go (table o) 2 (entry 1 q l r) (entry 1 q l r) := rfl

end TM17.Gather
#print axioms TM17.Gather.leftReturn
#print axioms TM17.Gather.rightReturn
#print axioms TM17.Gather.primeOutlet
#print axioms TM17.Gather.edge
