import StreamClock
/-! Full output semantics. Each even counterexample has exactly one event.
    The ordering is strict, including after a previous event. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace QuickStream
open ZeroStart

def output (n : Nat) : X := (12,fun j : Int => decide (2 ≤ j ∧ j < (n:Int)))

theorem ones (k i : Nat) (l : Bits) (h : i < k) :
    (pad true k l).getD i false=true := by
  induction k generalizing i with
  | zero => omega
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => rfl
    | succ i => exact ih _ (by omega)

theorem rest (k i : Nat) (h : k ≤ i) :
    (pad true k [false,false,false]).getD i false=false := by
  induction k generalizing i with
  | zero => exact SameBits.zeros 3 i
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => omega
    | succ i => exact ih _ (by omega)

theorem shape (n : Nat) (big : 4 ≤ n) : report n=output n := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  change (report n).2 i=true ↔ decide (2 ≤ i ∧ i < (n:Int))=true
  rw [decide_eq_true_eq]
  cases i with
  | negSucc j =>
    have h : (report n).2 (Int.negSucc j)=false := SameBits.zeros 3 j
    rw [h]
    exact iff_of_false (by decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:Int) from rfl]
    match j with
    | 0 => exact iff_of_false (show ¬false=true by decide) (by omega)
    | 1 => exact iff_of_false (show ¬false=true by decide) (by omega)
    | j+2 =>
      change (pad true (n-3+1) [false,false,false]).getD j false=true ↔ _
      by_cases h : j < n-3+1
      · exact iff_of_true (ones _ _ _ h) (by omega)
      rw [rest _ _ (by omega)]
      exact iff_of_false (by decide) (by omega)

theorem outputAlarm (n : Nat) : alarm (output n) := by
  refine ⟨rfl,?_,?_⟩ <;> simp [output]

theorem outputInj {n m : Nat} (a : 4 ≤ n) (b : 4 ≤ m) (e : output n=output m) : n=m := by
  have h (i : Int) : (2 ≤ i ∧ i < (n:Int)) ↔ (2 ≤ i ∧ i < (m:Int)) := by
    have v := congrArg (fun x : X => x.2 i) e
    simpa only [output,decide_eq_decide] using v
  have x := h n
  have y := h m
  omega

theorem decode {t : Nat} (h : alarm (trace t)) :
    ∃ n, BadEven n ∧ trace t=output n ∧ (n+1)^2+301 ≤ 2*t := by
  obtain ⟨T,R,c⟩ := clock
  obtain ⟨k,b,rfl⟩ := c.locate t h
  exact ⟨_,b,(c.read _ b).trans (shape _ b.1),c.time _ b⟩

theorem sound {t n : Nat} (big : 4 ≤ n) (e : trace t=output n) :
    BadEven n ∧ (n+1)^2+301 ≤ 2*t ∧ n ≤ 2*t+4 := by
  obtain ⟨m,b,h,l⟩ := decode (show alarm (trace t) by rw [e];exact outputAlarm _)
  have eq := outputInj big b.1 (e.symm.trans h)
  subst m
  exact ⟨b,l,by nlinarith⟩

theorem complete {n : Nat} (b : BadEven n) : ∃ t, trace t=output n := by
  obtain ⟨T,R,c⟩ := clock
  obtain ⟨k,rfl⟩ := indexBad b
  exact ⟨_,(c.read _ b).trans (shape _ b.1)⟩

theorem order {t u n m : Nat} (bn : 4 ≤ n) (bm : 4 ≤ m)
    (e : trace t=output n) (f : trace u=output m) : t < u ↔ n < m := by
  obtain ⟨T,R,c⟩ := clock
  obtain ⟨i,b,rfl⟩ := c.locate t (by rw [e];exact outputAlarm _)
  obtain ⟨j,g,rfl⟩ := c.locate u (by rw [f];exact outputAlarm _)
  have x := outputInj bn b.1 (e.symm.trans ((c.read _ b).trans (shape _ b.1)))
  have y := outputInj bm g.1 (f.symm.trans ((c.read _ g).trans (shape _ g.1)))
  rw [c.ordered.lt_iff_lt,x,y]
  unfold rowN
  omega

theorem exactly (n : Nat) (big : 4 ≤ n) :
    BadEven n ↔ ∃! t, trace t=output n := by
  constructor
  · intro b
    obtain ⟨t,e⟩ := complete b
    refine ⟨t,e,fun u f => ?_⟩
    have h := order big big e f
    have j := order big big f e
    omega
  rintro ⟨t,e,_⟩
  exact (sound big e).1

theorem signals : (∃ t, alarm (trace t)) ↔ ∃ n, BadEven n := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,b,_⟩ := decode a
    exact ⟨n,b⟩
  rintro ⟨n,b⟩
  obtain ⟨t,e⟩ := complete b
  exact ⟨t,by rw [e];exact outputAlarm _⟩

end QuickStream
#print axioms QuickStream.decode
#print axioms QuickStream.sound
#print axioms QuickStream.order
#print axioms QuickStream.exactly
#print axioms QuickStream.signals
