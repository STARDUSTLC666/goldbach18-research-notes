import LiftMove
/-! Exact arithmetic for the blank-start Lift17 machine. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 8192
namespace TM17.Lift

structure Frame where
  p : ℕ
  u : ℕ
  k : ℕ
  deriving DecidableEq

namespace Frame
def q (x : Frame) := x.u+x.k+1
def total (x : Frame) := x.p+x.q
def valid (x : Frame) := 3≤x.p ∧ 0<x.u ∧ 3≤x.q
def config (x : Frame) := view (entry x.p x.u x.k [] [])

def next (x : Frame) : Frame :=
  if x.p.Prime then
    if x.q.Prime then ⟨x.total-1,2,0⟩
    else ⟨x.total-mark x.q-1,mark x.q,1⟩
  else ⟨x.p-1,x.u+1,x.k⟩

def cost (x : Frame) :=
  if x.p.Prime then testTime x.p+(x.q+3)+testTime x.q+(2*x.total+16)
  else testTime x.p+(2*x.p+mark x.p+11)

variable {x : Frame} {n : ℕ}

theorem padding (x : Frame) (r : Bits) (hr : AllZero r) :
    view (entry x.p x.u x.k [] r)=x.config := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one x.u (zero 1 (one x.k (false::r))))[j]?.getD false =
        (one x.u (zero 1 (one x.k [false])))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      have a : ∀ i, (false::r)[i]?.getD false=false := allZero_cons hr
      have b : ∀ i, [false][i]?.getD false=false := allZero_cons allZero_nil
      simp [one,zero,read_rep,a,b]

theorem bounds (hn : 3≤n) (bad : ¬n.Prime) :
    0<mark n ∧ 2*(mark n+1)≤n := by
  have h := (test (by omega : 2≤n) [] []).1
  have ne : mark n≠0 := fun e => bad (h.zero.mp e)
  have lt := h.proper
  obtain ⟨z,hz⟩ := h.divisor
  have big : 2≤z := by
    rcases z with _|_|z
    · rw [Nat.mul_zero] at hz;omega
    · rw [Nat.mul_one] at hz;omega
    · omega
  exact ⟨by omega,by rw [Nat.mul_comm]; exact (Nat.mul_le_mul_left _ big).trans hz.ge⟩

theorem onLeft (h : x.valid) (bad : ¬x.p.Prime) :
    run board x.config (testTime x.p+(2*x.p+mark x.p+11)) =
      some (config ⟨x.p-1,x.u+1,x.k⟩) := by
  obtain ⟨a,b⟩ := bounds h.1 bad
  have g := (test (by omega : 2≤x.p) [false,false] (word x.u x.k [])).2
  exact iterate_sound (g.plus (splitLeft a (by omega : mark x.p+3≤x.p) x.u x.k [] []))

theorem onPrime (h : x.valid) (prime : x.p.Prime) (r : Bits) (hr : AllZero r) :
    run board x.config (testTime x.p+(x.q+3)+testTime x.q) =
      some (view (gate x.q (mark x.q) (one x.p [false,false,false]) r)) := by
  obtain ⟨hp,hu,hq⟩ := h
  obtain ⟨a,g⟩ := test (by omega : 2≤x.p) [false,false] (word x.u x.k r)
  rw [a.zero.mpr prime] at g
  have f := advance x.p hu x.k (rfl : x.u+x.k+1=x.q) [] r
  have e := (test (by omega : 2≤x.q) (one x.p [false,false,false]) r).2
  have z := iterate_sound ((g.plus f).plus e)
  rw [←padding x r hr]
  exact z

theorem onBoth (h : x.valid) (prime : x.p.Prime) (good : x.q.Prime) :
    run board x.config (testTime x.p+(x.q+3)+testTime x.q+(2*x.total+16)) =
      some (config ⟨x.total-1,2,0⟩) := by
  have mid := onPrime h prime [false,false] (allZero_zero 2 allZero_nil)
  rw [(test good.two_le [] []).1.zero.mpr good] at mid
  rw [run_add,mid,Option.bind_some]
  exact iterate_sound (double h.1 h.2.2 [] [])

theorem onRight (h : x.valid) (prime : x.p.Prime) (bad : ¬x.q.Prime) :
    run board x.config (testTime x.p+(x.q+3)+testTime x.q+(2*x.total+16)) =
      some (config ⟨x.total-mark x.q-1,mark x.q,1⟩) := by
  obtain ⟨a,b⟩ := bounds h.2.2 bad
  rw [run_add,onPrime h prime [false] (allZero_cons allZero_nil),Option.bind_some]
  exact iterate_sound (splitRight h.1 a (by omega : mark x.q+2≤x.q) [] [])

theorem transition (h : x.valid) :
    run board x.config x.cost=some x.next.config := by
  unfold cost next
  split
  · rename_i prime
    split
    · exact onBoth h prime (by assumption)
    · exact onRight h prime (by assumption)
  · exact onLeft h (by assumption)

theorem closed (h : x.valid) : x.next.valid := by
  obtain ⟨hp,hu,hq⟩ := h
  unfold next
  split
  · split
    · simp [valid,q,total]; unfold q at hq;omega
    · obtain ⟨a,b⟩ := bounds hq (by assumption)
      simp only [valid,total,q] at *
      omega
  · obtain ⟨a,b⟩ := bounds hp (by assumption)
    simp only [valid,q] at *
    omega

theorem progress (h : x.valid) :
    (x.p.Prime → x.total < x.next.total ∧ x.next.total ≤ 2*x.next.p) ∧
    (¬x.p.Prime → x.total=x.next.total ∧ x.next.p<x.p) := by
  obtain ⟨hp,hu,hq⟩ := h
  constructor
  · intro prime
    rw [next,ite_eq_left prime]
    split
    · simp only [total,q] at *;omega
    · obtain ⟨a,b⟩ := bounds hq (by assumption)
      simp only [total,q] at *;omega
  · intro bad
    rw [next,ite_eq_right bad]
    simp only [total,q] at *;omega

theorem moves (h : x.valid) : reaches board x.config x.next.config := by
  refine ⟨x.cost,?_,transition h⟩
  unfold cost
  split <;> omega

end Frame
def first : Frame := ⟨7,2,0⟩

set_option maxRecDepth 65536 in
set_option maxHeartbeats 12000000 in
theorem boot : run board (blank 0) 510=some first.config := by
  let z : Tape 17 := R 0 (zero 3 []) (zero 13 [])
  have start : view z=blank 0 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 3 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 12 allZero_nil j
  have bootZ : Go board 510 z (entry 7 2 0 [] []) := by unfold Go;decide +kernel
  rw [←start]
  exact iterate_sound bootZ

end TM17.Lift
#print axioms TM17.Lift.Frame.transition
#print axioms TM17.Lift.Frame.closed
#print axioms TM17.Lift.Frame.progress
#print axioms TM17.Lift.boot
