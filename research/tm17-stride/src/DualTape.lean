import DualJoin
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
17-state controller, two unused J0 and Q0 instructions and the TM17 tape semantics.
-/
/-! Actual paths on the infinite relative integer tape. The double-prime
case ends at J0, without making any assumption about the next step. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Dual
variable (o : Hole) {p q : ℕ}

/-- D0 after a successful right trial reaches the free slot J0. -/
theorem rightTest (p : ℕ) (hq : q.Prime) (l r : Bits) :
    Go (table o) (q+2+testTime q+2) (midZ p q l r) (signalZ p q l r) := by
  have finish : Go (table o) 2 (accepted q (firstWord p l) (false::r))
      (signalZ p q l r) := rfl
  exact ((rightEntry o p hq.two_le l r).plus
    (primeTest o hq (firstWord p l) (false::r))).plus finish

/-- P0 D1 followed by P1^p returns to the left failure path.
Here Q is the old R. The separator must stay blank. -/
theorem rightFail (p : ℕ) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table o) (q+2+rejectTime q+(p+2)) (midZ p q l r) (homeZ p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have bridge : Go (table o) 2 (rejected q (firstWord p l) (false::r))
      (L 15 (one p (false::false::false::l)) (true::y)) := rfl
  have sweep := Go.sweepL (show act (table o) 15 true=some (true,false,15) from rfl)
    p (false::false::false::l) (true::y)
  rw [rep_push] at sweep
  have path := (rightEntry o p hq l r).plus
    (compositeTest o hq bad (firstWord p l) (false::r))
  exact (path.plus (bridge.plus sweep)).time (by omega)

/-- Common P0 D0 O0 J1 Q1 C1^(p−1) C0 suffix. -/
theorem restore (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table o) (p+5) (homeZ p q l r) (pairZ (p-1) (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := true::true::false::false::false::l
  let y := false::one (q+1) (false::false::r)
  have start : Go (table o) 5 (homeZ (k+2) q l r) (R 2 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act (table o) 2 true=some (false,true,2) from rfl)
    (k+1) x y
  have last : Go (table o) 1 (R 2 (zero (k+1) x) y)
      (pairZ (k+2-1) (q+1) l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def successTime (p q : ℕ) : ℕ := testTime p+(q+2+testTime q+2)
def leftTime (p : ℕ) : ℕ := rejectTime p+(p+5)
def rightTime (p q : ℕ) : ℕ := testTime p+(q+2+rejectTime q+(p+2))+(p+5)

theorem doubleZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table o) (successTime p q) (pairZ p q l r) (signalZ p q l r) :=
  (leftTest o hp q l r).plus (rightTest o p hq l r)

theorem leftZ (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table o) (leftTime p) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  (leftFail o hp bad q l r).plus (restore o hp q l r)

theorem rightZ (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (table o) (rightTime p q) (pairZ p q l r) (pairZ (p-1) (q+1) l r) :=
  ((leftTest o hp q l r).plus (rightFail o p hq bad l r)).plus (restore o hp.two_le q l r)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) :
    run (table o) (pair' p q) (successTime p q)=some (signal p q) := by
  have h := iterate_sound (doubleZ o hp hq [] [])
  rwa [viewPair p q (by have := hp.two_le; omega) allZero_nil allZero_nil,
    viewSignal p q allZero_nil allZero_nil] at h

theorem leftComposite (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    run (table o) (pair' p q) (leftTime p)=some (pair' (p-1) (q+1)) := by
  have h := iterate_sound (leftZ o hp bad q [] [])
  rwa [viewPair p q (by omega) allZero_nil allZero_nil,
    viewPair (p-1) (q+1) (by omega) allZero_nil allZero_nil] at h

theorem rightComposite (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) :
    run (table o) (pair' p q) (rightTime p q)=some (pair' (p-1) (q+1)) := by
  have h := iterate_sound (rightZ o hp hq bad [] [])
  have := hp.two_le
  rwa [viewPair p q (by omega) allZero_nil allZero_nil,
    viewPair (p-1) (q+1) (by omega) allZero_nil allZero_nil] at h

theorem success (hp : p.Prime) (hq : q.Prime) :
    reaches (table o) (pair' p q) (signal p q) :=
  ⟨_,by unfold successTime;omega,doublePrime o hp hq⟩

theorem failure (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    reaches (table o) (pair' p q) (pair' (p-1) (q+1)) := by
  by_cases first : p.Prime
  · exact ⟨_,by unfold rightTime;omega,rightComposite o first hq (fun h => bad ⟨first,h⟩)⟩
  exact ⟨_,by unfold leftTime;omega,leftComposite o hp first q⟩

theorem signalRead (p q : ℕ) : (signal p q).2 0=false := by apply decide_eq_false;omega

theorem openExit (p q : ℕ) : step (table o) (signal p q)=none ↔ o.1=none := by
  unfold step
  rw [signalRead]
  simp [table,signal]

end TM17.Dual
#print axioms TM17.Dual.rightTest
#print axioms TM17.Dual.rightFail
#print axioms TM17.Dual.restore
#print axioms TM17.Dual.doublePrime
#print axioms TM17.Dual.leftComposite
#print axioms TM17.Dual.rightComposite
#print axioms TM17.Dual.success
#print axioms TM17.Dual.failure
#print axioms TM17.Dual.openExit
