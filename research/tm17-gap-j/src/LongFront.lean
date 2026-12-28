import LongBase
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Long
open Split (trial mark testTime)
variable {p q n : ℕ}

def baseZ (p : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::false::l)) (false::r)

def pairZ (p q : ℕ) (l r : Bits) : Tape 17 := baseZ p l (one q (false::r))

def firstWord (p : ℕ) (l : Bits) := one p (false::false::false::l)

def mid (p : ℕ) (l r : Bits) : Tape 17 := R 3 (false::firstWord p l) (false::r)

def testingZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::one q (false::firstWord p l)) (false::r)

theorem bootAnyZ (l r : Bits) :
    Go table 69 (R 0 (zero 3 l) (zero 7 r)) (pairZ 2 2 l r) := by rfl

theorem bootZ : Go table 69 (R 0 (zero 3 []) (zero 7 [])) (pairZ 2 2 [] []) :=
  bootAnyZ [] []

theorem baseTest (hp : 2≤p) (l r : Bits) :
    Split.Marker p (mark p) ∧
    Go table (testTime p) (baseZ p l r) (gate p (mark p) (false::false::l) r) := by
  have g := check hp (false::false::l) r
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem leftTest (hp : p.Prime) (l r : Bits) :
    Go table (testTime p) (baseZ p l r) (mid p l r) := by
  obtain ⟨h,g⟩ := baseTest hp.two_le l r
  rw [h.zero.mpr hp] at g
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go table (q+3) (mid p l (one q (false::r))) (trial (q-2) 0 (firstWord p l) r) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go table 4 (mid p l (one (e+2) (false::r)))
      (R 1 x (one (e+1) (false::r))) := by rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (start.plus scan).time (by omega)

def exitTime (p q : ℕ) := testTime p+(q+3)+testTime q

theorem rightTest (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Split.Marker q (mark q) ∧
    Go table (exitTime p q) (pairZ p q l r) (gate q (mark q) (firstWord p l) r) := by
  obtain ⟨h,g⟩ := check hq (firstWord p l) r
  exact ⟨h,((leftTest hp l _).plus (rightEntry p hq l r)).plus g⟩

theorem exitZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (exitTime p q) (pairZ p q l r) (testingZ p q l r) := by
  obtain ⟨h,g⟩ := rightTest hp hq.two_le l r
  rw [h.zero.mpr hq] at g
  exact g

/-- J1 O1 Q1 M1 followed by n-1 visits to B1. The far tails are unchanged. -/
theorem assemble (hn : 1≤n) (l r : Bits) :
    Go table (n+3) (R 9 (false::false::false::l) (one (n+1) (false::r)))
      (baseZ n l r) := by
  obtain ⟨e,rfl⟩ : ∃ e,n=e+1 := ⟨n-1,by omega⟩
  let x := true::true::false::false::false::l
  have start : Go table 4 (R 9 (false::false::false::l) (one (e+1+1) (false::r)))
      (R 1 x (one e (false::r))) := by rfl
  have finish := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    e x (false::r)
  exact (start.plus finish).time (by omega)

/-- P1^n P0 C0 J0^3 joins a run of n ones to another of m+1 ones.
The same motion handles both merging and left rejection. -/
theorem pack (n m : ℕ) (hn : 1≤n) (l r : Bits) :
    Go table (2*n+m+8) (L 15 (firstWord n l) (one (m+1) (false::r)))
      (baseZ (n+m) l r) := by
  let t := false::r
  let x := false::false::false::l
  have sweep := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    n x (one (m+1) t)
  unfold one at sweep
  rw [rep_add] at sweep
  have back : Go table 5 (L 15 x (one (n+m+1) t))
      (R 9 x (one (n+m+1) t)) := by rfl
  exact ((sweep.plus back).plus (assemble (by omega : 1≤n+m) l r)).time (by omega)

end TM17.Long
#print axioms TM17.Long.bootAnyZ
#print axioms TM17.Long.leftTest
#print axioms TM17.Long.rightEntry
#print axioms TM17.Long.exitZ
#print axioms TM17.Long.assemble
#print axioms TM17.Long.pack
