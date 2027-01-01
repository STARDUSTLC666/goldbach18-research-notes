import PortProbe
/-! Exact times up to the first unconstrained port under the 19 Bare equations.
The proofs of the sweeps follow ZeroStart, with times, without using a wrap. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}
variable {i j : σ} {a b : Bool} {t u : ℕ} {p y z : Zipper σ}

def Go (P : Rules σ) (t : ℕ) (p y : Zipper σ) : Prop :=
  iter (tick P) p t = some y

theorem Go.chain (h : Go P t p y) (l : Go P u y z) : Go P (t+u) p z := followed h l

theorem Go.time (h : Go P t p y) (e : t=u) : Go P u p y := e ▸ h

theorem R (h : P i a = some (b,true,j)) (l r : Bits) :
    Go P 1 ⟨i,l,a::r⟩ ⟨j,b::l,r⟩ := by
  change (P i a).map _ = _
  rw [h];rfl

theorem L (h : P i a = some (b,false,j)) (l r : Bits) :
    Go P 1 ⟨i,l,a::r⟩ (Lpos j l (b::r)) := by
  change (P i a).map _ = _
  rw [h];rfl

theorem sweepR (h : P i a = some (b,true,i)) (n : ℕ) (l r : Bits) :
    Go P n ⟨i,l,pad a n r⟩ ⟨i,pad b n l,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::l)
    rw [pad_append] at v
    exact ((R h _ _).chain v).time (by omega)

theorem sweepL (h : P i a = some (b,false,i)) (n : ℕ) (l r : Bits) :
    Go P n (Lpos i (pad a n l) r) (Lpos i l (pad b n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [pad_s]
    have v := ih (b::r)
    rw [pad_append] at v
    exact ((L h _ _).chain v).time (by omega)

theorem restore (h : Bare P q c) (a b s t : ℕ) (l r : Bits) :
    Go P (b+1+s+1) (swept q c a b s t l r) (ringPos q c a b (s+1) t l r) := by
  unfold swept ringPos
  rw [pad_s c.r]
  have f := sweepL h.restoreR b (c.w::pad (!c.z) s (c.z::ZeroStart.guard c t l))
    ((!c.v)::trail c a r)
  have g := f.chain (L h.divide _ _)
  have h1 := g.chain (sweepL h.restoreL s (c.z::ZeroStart.guard c t l) _)
  exact h1.chain (L h.again _ _)

theorem start (h : Bare P q c) (e t : ℕ) (l r : Bits) :
    Go P (e+4) (trial q c e t l r) (ringPos q c 0 e 1 t l r) := by
  unfold trial
  rw [pad_s]
  exact (((L h.beginTrial _ _).chain (L h.first _ _)).chain
    (restore h 0 e 0 t l r)).time (by omega)

theorem depart (h : Bare P q c) (a b s t : ℕ) (l r : Bits) :
    Go P (1+s+1) (ringPos q c a b s (t+1) l r) (forward q c a b s t l r) := by
  unfold ringPos ZeroStart.guard forward
  rw [pad_s c.x]
  exact ((R h.count _ _).chain (sweepR h.initialRun s _ _)).chain (R h.middle _ _)

theorem advance (h : Bare P q c) (a b s t : ℕ) (l r : Bits) :
    Go P (2*(s+b+1)+5) (ringPos q c a (b+1) s (t+1) l r)
      (ringPos q c (a+1) b (s+1) t l r) := by
  have d := depart h a (b+1) s t l r
  unfold forward at d
  have f := d.chain (sweepR h.advance (b+1) _ _)
  rw [pad_s (!c.w)] at f
  have g := (f.chain (L h.turn _ _)).chain (L h.reenter _ _)
  have v := restore h (a+1) b s t l r
  unfold swept trail at v
  rw [pad_s c.u] at v
  exact (g.chain v).time (by omega)

theorem straight (h : Bare P q c) (e j t : ℕ) (le : j ≤ e) (l r : Bits) :
    Go P (e+4+j*(2*e+7)) (trial q c e (t+j) l r)
      (ringPos q c j (e-j) (j+1) t l r) := by
  induction j generalizing t with
  | zero => simpa using start h e t l r
  | succ j ih =>
    have prev := ih (t+1) (by omega)
    rw [show t+1+j=t+(j+1) by omega,show e-j=e-(j+1)+1 by omega] at prev
    exact (prev.chain (advance h _ _ _ _ _ _)).time (by rw [Nat.succ_mul j];omega)

theorem read (h : Bare P q c) (a b s : ℕ) (l r : Bits) :
    Go P (1+s+1) (ringPos q c a b s 0 l r) (atK q c a b s l r) := by
  unfold ringPos atK
  exact ((R h.leave _ _).chain (sweepR h.finishL s _ _)).chain (R h.see _ _)

theorem arrive (h : Bare P q c) (e t : ℕ) (le : t ≤ e) (l r : Bits) :
    Go P (e+4+t*(2*e+7)+(1+(t+1)+1)) (trial q c e t l r)
      (atK q c t (e-t) (t+1) l r) := by
  have s := straight h e t 0 le l r
  rw [Nat.zero_add] at s
  exact s.chain (read h _ _ _ _ _)

end TM103.Half
#print axioms TM103.Half.arrive
