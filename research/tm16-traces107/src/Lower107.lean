import Free107
/-! A finite exploration for two machines on the SAME arbitrary tape.
When the head leaves the known interval, branch on both possible symbols.
The unvisited part is never restricted, even to finite support. -/
set_option autoImplicit false
set_option maxHeartbeats 700000000
set_option maxRecDepth 40000
namespace Shape107
open ZeroStart QuickStream
def testAll (v w : V) (s t : S) (l : Bits) (b : Bool) (r : Bits) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let p := op v s b
    let q := op w t b
    let u := p.2.2
    let z := q.2.2
    (inkDir p == inkDir q) &&
      if p.2.1 then
        match r with
        | [] => testAll v w u z (p.1::l) false [] n && testAll v w u z (p.1::l) true [] n
        | c::rest => testAll v w u z (p.1::l) c rest n
      else
        match l with
        | [] => testAll v w u z [] false (p.1::r) n && testAll v w u z [] true (p.1::r) n
        | c::rest => testAll v w u z rest c (p.1::r) n

def interval (x : Tape) (l : Bits) (b : Bool) (r : Bits) :=
  (∀ i : ℕ, ∀ a, l[i]?=some a → x (-((i:ℤ)+1))=a) ∧ x 0=b ∧
  (∀ i : ℕ, ∀ a, r[i]?=some a → x ((i:ℤ)+1)=a)

def parallel (v w : V) (s t : S) (x : Tape) (n : ℕ) :=
  ∀ i, i<n → inkDir (lane v ((step v)^[i] (s,x)))=inkDir (lane w ((step w)^[i] (t,x)))

variable {x : Tape} {l r : Bits} {a b : Bool}
theorem goR (h : interval x l b r) (p : Instr S) (d : p.2.1=true) :
    interval (place x p).2 (p.1::l) (x 1) r.tail := by
  refine ⟨?_,?_,?_⟩
  · intro i k e
    cases i with
    | zero =>
      have g : p.1=k := Option.some.inj e
      simpa [place,d] using g
    | succ i =>
      have eq := h.1 i k e
      simp only [place,d,ite_true]
      rw [show -(((i+1 : ℕ):ℤ)+1)+1 = -((i:ℤ)+1) by omega]
      rw [ite_eq_right (by omega : -((i:ℤ)+1)≠0)]
      exact eq
  · simp [place,d]
  · intro i k e
    have z : r[i+1]?=some k := by simpa using e
    simpa [place,d,show (i:ℤ)+1+1≠0 by omega] using h.2.2 (i+1) k z

theorem goL (h : interval x l b r) (p : Instr S) (d : p.2.1=false) :
    interval (place x p).2 l.tail (x (-1)) (p.1::r) := by
  refine ⟨?_,?_,?_⟩
  · intro i k e
    have z : l[i+1]?=some k := by simpa using e
    have eq := h.1 (i+1) k z
    simp only [place,d,Bool.false_eq_true,ite_false]
    rw [show -((i:ℤ)+1)+(-1) = -(((i+1 : ℕ):ℤ)+1) by omega]
    rw [ite_eq_right (by omega : -(((i+1 : ℕ):ℤ)+1)≠0)]
    exact eq
  · simp [place,d]
  · intro i k e
    cases i with
    | zero =>
      have g : p.1=k := Option.some.inj e
      simpa [place,d] using g
    | succ i =>
      have eq := h.2.2 i k e
      simp only [place,d,Bool.false_eq_true,ite_false]
      rw [show (((i+1 : ℕ):ℤ)+1)+(-1)=(i:ℤ)+1 by omega,ite_eq_right (by omega : (i:ℤ)+1≠0)]
      exact eq

theorem join {v w : V} {s t : S} {n : ℕ} (e : inkDir (lane v (s,x))=inkDir (lane w (t,x)))
    (p : parallel v w (lane v (s,x)).2.2 (lane w (t,x)).2.2 (step v (s,x)).2 n) :
    parallel v w s t x (n+1) := by
  have same : (step v (s,x)).2=(step w (t,x)).2 := by
    have g := Prod.mk.inj e
    simp only [step,place,g.1,g.2]
  intro i l
  cases i with
  | zero => exact e
  | succ i =>
    rw [Function.iterate_succ_apply,Function.iterate_succ_apply]
    have g : step w (t,x)=((lane w (t,x)).2.2,(step v (s,x)).2) := Prod.ext rfl same.symm
    rw [g]
    exact p i (by omega)

theorem sound {v w : V} {s t : S} {n : ℕ}
    (h : interval x l b r) (check : testAll v w s t l b r n=true) :
    parallel v w s t x n := by
  induction n generalizing x s t b l r with
  | zero => exact fun i z => by omega
  | succ n ih =>
    rw [testAll.eq_def] at check
    simp only [Bool.and_eq_true,beq_iff_eq] at check
    apply join
    · simpa only [lane,h.2.1] using check.1
    simp only [step,lane,h.2.1]
    have c := check.2
    cases d : (op v s b).2.1 with
    | true =>
      rw [d,ite_eq_left rfl] at c
      apply ih (goR h _ d)
      cases r with
      | nil =>
        rw [Bool.and_eq_true] at c
        cases x 1 <;> [exact c.1;exact c.2]
      | cons y r =>
        have e : x 1=y := h.2.2 0 y rfl
        rw [e];exact c
    | false =>
      rw [d,ite_eq_right (by decide : false≠true)] at c
      apply ih (goL h _ d)
      cases l with
      | nil =>
        rw [Bool.and_eq_true] at c
        cases x (-1) <;> [exact c.1;exact c.2]
      | cons y l =>
        have e : x (-1)=y := h.1 0 y rfl
        rw [e];exact c

def prefixEq (v w : V) (f : Tape) (n : ℕ) := ∀ i, i<n → out v f i=out w f i
theorem onAny (f : Tape) : prefixEq 0 1 f 29 := by
  have g : ∀ c : Bool, testAll 0 1 0 0 [] c [] 29=true := by decide +kernel
  exact sound (x:=f) (by simp [interval]) (g (f 0))

theorem onBoth (f : Tape) (b : f 0=false) (l : f (-1)=true) : prefixEq 0 1 f 31 := by
  have g : testAll 0 1 0 0 [true] false [] 31=true := by decide +kernel
  apply sound (x:=f) _ g
  refine ⟨?_,b,by simp⟩
  intro i a e
  cases i with
  | zero => cases e;exact l
  | succ => simp at e

theorem firstTwo (v w : V) (f : Tape) : prefixEq v w f 2 := by
  have g : ∀ v w : V, ∀ c : Bool, testAll v w 0 0 [] c [] 2=true := by decide +kernel
  exact sound (x:=f) (by simp [interval]) (g v w (f 0))
end Shape107
#print axioms Shape107.onAny
#print axioms Shape107.onBoth
#print axioms Shape107.firstTwo
