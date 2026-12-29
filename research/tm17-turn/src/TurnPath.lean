import TurnCore
/-! A checked finite walk from state C on blank tape. The calculation
tracks only the two candidate numbers, the remaining zero padding,
and an exact cumulative count of ordinary tape steps. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 40000
namespace TM17.Turn
open Split (testTime mark)

structure Record where
  p : ℕ
  q : ℕ
  padding : ℕ
  time : ℕ
  deriving DecidableEq

def candidate (x : Record) := point x.p x.q [] (zero x.padding [])

def next (x : Record) :=
  let p := x.p
  let q := x.q
  if 3≤p ∧ 2≤q then
    if p.Prime then
      if q.Prime ∧ 2≤x.padding then
        Record.mk (p+q-1) 3 (x.padding-2) (x.time+liftCost p q)
      else x
    else Record.mk (p-1) (q+1) x.padding (x.time+(testTime p+turnCost p (mark p)))
  else x

def Valid (x : Record) :=
  run table (blank 2) x.time=some (view (candidate x))

theorem advance {x : Record} (hx : Valid x) : Valid (next x) := by
  unfold next
  dsimp only
  split
  · rename_i h
    split
    · rename_i hp
      split
      · rename_i hq
        unfold Valid at *
        unfold candidate at hx
        rw [show x.padding=x.padding-2+2 by omega] at hx
        change run table (blank 2) (x.time+liftCost x.p x.q)=_
        rw [run_add,hx,Option.bind_some]
        exact iterate_sound (lift hp hq.1 [] (zero (x.padding-2) []))
      · exact hx
    · rename_i bad
      unfold Valid at *
      change run table (blank 2) (x.time+_)=_
      rw [run_add,hx,Option.bind_some]
      exact iterate_sound (skip h.1 bad x.q [] (zero x.padding []))
  · exact hx

def path : ℕ → Record
  | 0 => ⟨3,3,92,54⟩
  | n+1 => next (path n)

theorem correct (n : ℕ) : Valid (path n) := by
  induction n with
  | zero =>
    have e : view (pad [] (zero 92 []))=blank 2 := by
      apply Prod.ext
      · rfl
      funext i
      cases i with
      | negSucc j => exact allZero_zero 6 allZero_nil j
      | ofNat j =>
        cases j with
        | zero => rfl
        | succ j => exact allZero_zero 5 (allZero_zero 92 allZero_nil) j
    have hb := iterate_sound (load [] (zero 92 []))
    rw [e] at hb
    exact hb
  | succ _ ih => exact advance ih

theorem compute : path 114=⟨89,9,0,11101838⟩ := by decide +kernel

theorem fromBlank : run table (blank 2) 11101838=some (view (point 89 9 [] [])) := by
  have h := correct 114
  rw [compute] at h
  exact h

end TM17.Turn
#print axioms TM17.Turn.compute
#print axioms TM17.Turn.fromBlank
