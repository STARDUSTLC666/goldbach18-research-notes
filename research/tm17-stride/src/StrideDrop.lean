import StrideTrial
/-! The two-cell update, including times and exterior words.
Adapted from Dual17 by STARDUSTLC666 under Apache-2.0. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Stride
open Dual (Slot homeZ pairZ pair' signalZ signal successTime dropTime
  testTime viewPair viewSignal signalRead)
variable (o : Slot) {p q : ℕ}

theorem restore (hp : 3≤p) (q : ℕ) (l r : Bits) :
    Go (board o) (p+6) (homeZ p q l r) (pairZ (p-2) (q+2) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+3 := ⟨p-3,by omega⟩
  let x := true::true::false::false::false::l
  let y := false::one (q+1) (false::false::r)
  have start : Go (board o) 5 (homeZ (k+3) q l r) (R 2 x (one (k+2) y)) := rfl
  have scan := Go.sweepR (show act (board o) 2 true=some (false,true,2) from rfl)
    (k+2) x y
  have last : Go (board o) 2 (R 2 (zero (k+2) x) y)
      (pairZ (k+3-2) (q+2) l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem doubleZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (board o) (successTime p q) (pairZ p q l r) (signalZ p q l r) :=
  (leftTest o hp q l r).plus (rightTest o p hq l r)

theorem leftZ (hp : 3≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (board o) (Dual.leftTime p+1) (pairZ p q l r) (pairZ (p-2) (q+2) l r) :=
  ((leftFail o (by omega) bad q l r).plus (restore o hp q l r)).time (by unfold Dual.leftTime;omega)

theorem rightZ (hp : 3≤p) (prime : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (board o) (Dual.rightTime p q+1) (pairZ p q l r) (pairZ (p-2) (q+2) l r) :=
  (((leftTest o prime q l r).plus (rightFail o p hq bad l r)).plus
    (restore o hp q l r)).time (by unfold Dual.rightTime;omega)

theorem doublePrime (hp : p.Prime) (hq : q.Prime) :
    run (board o) (pair' p q) (successTime p q)=some (signal p q) := by
  have h := iterate_sound (doubleZ o hp hq [] [])
  rwa [viewPair p q (by have := hp.two_le; omega) allZero_nil allZero_nil,
    viewSignal p q allZero_nil allZero_nil] at h

theorem reject (hp : 3≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    run (board o) (pair' p q) (dropTime p q+1)=some (pair' (p-2) (q+2)) := by
  have g : Go (board o) (dropTime p q+1) (pairZ p q [] []) (pairZ (p-2) (q+2) [] []) := by
    unfold dropTime
    split
    · exact rightZ o hp (by assumption) hq (fun b => bad ⟨by assumption,b⟩) [] []
    · exact leftZ o hp (by assumption) q [] []
  have h := iterate_sound g
  rwa [viewPair p q (by omega) allZero_nil allZero_nil,
    viewPair (p-2) (q+2) (by omega) allZero_nil allZero_nil] at h

def atSlot (x : Config 17) : Prop := x.1=9 ∧ x.2 0=false
variable {x y z : Config 17} {i t : ℕ}

theorem sameStep (alive : step (board none) x=some y) :
    ¬atSlot x ∧ step (board o) x=some y := by
  by_cases state : x.1=9
  · have bit : x.2 0=true := by
      cases e : x.2 0
      · unfold step at alive
        rw [state,e] at alive
        contradiction
      · rfl
    refine ⟨fun h => Bool.false_ne_true (h.2.symm.trans bit),?_⟩
    unfold step at alive ⊢
    rw [state,bit] at alive ⊢
    exact alive
  · have eq : board o x.1=board none x.1 := by
      have cases0 : x.1=0 ∨ x.1=1 ∨ x.1=2 ∨ x.1=3 ∨ x.1=4 ∨ x.1=5 ∨ x.1=6 ∨ x.1=7 ∨ x.1=8 ∨ x.1=10 ∨ x.1=11 ∨ x.1=12 ∨ x.1=13 ∨ x.1=14 ∨ x.1=15 ∨ x.1=16 := by omega
      rcases cases0 with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> rfl
    refine ⟨fun h => state h.1,?_⟩
    unfold step
    rw [eq]
    exact alive

private lemma early (g : run (board none) x t=some y) (le : i≤t) :
    ∃ z, run (board none) x i=some z := by
  rw [← Nat.add_sub_of_le le,run_add] at g
  obtain ⟨w,h,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨w,h⟩

theorem independence (g : run (board none) x t=some y) (le : i≤t) :
    run (board o) x i=run (board none) x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨w,path⟩ := early g le
    change (run (board none) x i).bind (step (board none))=some w at path
    obtain ⟨v,prefixPath,last⟩ := Option.bind_eq_some_iff.mp path
    change (run (board o) x i).bind _=(run (board none) x i).bind _
    rw [ih (by omega),prefixPath]
    exact (sameStep o last).2.trans last.symm

theorem avoids (g : run (board none) x t=some y) (lt : i<t)
    (h : run (board o) x i=some z) : ¬atSlot z := by
  rw [independence o g lt.le] at h
  obtain ⟨w,path⟩ := early g (show i+1≤t by omega)
  change (run (board none) x i).bind (step (board none))=some w at path
  rw [h] at path
  exact (sameStep o (x:=z) (y:=w) path).1

end TM17.Stride
#print axioms TM17.Stride.doublePrime
#print axioms TM17.Stride.leftZ
#print axioms TM17.Stride.rightZ
#print axioms TM17.Stride.reject
#print axioms TM17.Stride.avoids
