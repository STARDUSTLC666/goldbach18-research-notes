import TmGoldbach17BlankSearch
/-! Restart past a signal. The old rule set is used only for the internal walk.
    The Quick16 state map and complete blank-tape semantics follow separately. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace QuickStream
open ZeroStart ZeroStart.Glory ZeroStart.Ascent ZeroStart.Ascent.S

abbrev Z := Zipper S
abbrev old := tick prog

def afterBit (n : Nat) : Z :=
  ⟨B, pad false 6 [], false :: block (n-2) [false,false]⟩

theorem shortWalk (k : Nat) :
    iter old (afterBit (k+2)) 34 =
      some (flag 1 0 [false] (block (k+1) [false,false])) := by
  unfold afterBit block
  rw [Nat.add_sub_cancel,pad_s true k]
  rfl

theorem evenFails {n : Nat} (big : 8 ≤ n) (ev : Even n) : ¬ n.Prime := by
  intro hp
  obtain ⟨i,hi⟩ := ev
  have := odd_or_two' hp
  omega

theorem roundTrip (n : Nat) (big : 8 ≤ n) (ev : Even n) :
    Path old (afterBit n)
      (slider 0 (false :: block 1 [false]) (block n [false,false])) := by
  have hw := shortWalk (n-2)
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at hw
  apply ZeroStart.Path.trans (show Path old _ _ from ⟨_,hw⟩)
  have ho := positive 1 (n-2) [] [false,false]
  rw [Nat.sub_add_cancel (by omega : 2 ≤ n)] at ho
  apply ho.trans
  obtain ⟨a,s,hit,size,trialPath⟩ :=
    fullTrial core n (n-2) 0 (block 1 [false]) [false,false] (by omega) (by omega)
  cases a with
  | zero => exact False.elim (evenFails big ev (hit.prime.mpr rfl))
  | succ a =>
    apply trialPath.trans
    have h := negative s a (block 1 [false]) [false,false]
    rwa [show s+a+2=n by omega] at h

theorem sweep (n : Nat) (big : 8 ≤ n) :
    Path old (slider 0 (false :: block 1 [false]) (block n [false,false]))
      (point n 2 [false] [false]) := by
  apply ZeroStart.Path.trans (show Path old (slider 0 (false :: block 1 [false]) (block n [false,false])) (⟨P,pad false 5 [],block n [false,false]⟩ : Z)
    from ⟨17,rfl⟩)
  apply (across (show prog P true = some (true,true,P) from rfl)
    n (pad false 5 []) [false,false,false]).trans
  obtain ⟨k,rfl⟩ : ∃ k, n=k+2 := ⟨n-2,by omega⟩
  unfold point trial
  rw [Nat.add_sub_cancel,pad_s true (k+1),pad_s true k]
  exact ⟨3,rfl⟩

theorem restart (n : Nat) (big : 8 ≤ n) (ev : Even n) :
    Path old (afterBit n) (point n 2 [false] [false]) :=
  (roundTrip n big ev).trans (sweep n big)

end QuickStream
#print axioms QuickStream.restart
