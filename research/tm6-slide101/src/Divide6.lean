import Slide6
/-! Closed form time, quotient and remainder for the six-state register. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
namespace Slide6
open SixTape

def cost (s d t q r : ℕ) :=
  (2*s+2*d+3)*t + (d+1)*q*(d*(q-1)+2*r) + (2*d+4)*q
def time (s d t : ℕ) := cost s d t (t/d) (t%d)

theorem gap (d t : ℕ) :
    (t+1)%d = (t%d+1)%d := by rw [Nat.mod_add_mod]

theorem quores (t d : ℕ) (h : 0<d) :
    ((t+1)/d=t/d ∧ (t+1)%d=t%d+1 ∧ t%d+1<d) ∨
    ((t+1)/d=t/d+1 ∧ (t+1)%d=0 ∧ t%d+1=d) := by
  have lt := Nat.mod_lt t h
  have a := Nat.mod_add_div t d
  have b := Nat.mod_add_div (t+1) d
  have e := gap d t
  by_cases z : t%d+1=d
  · rw [z,Nat.mod_self] at e
    right
    refine ⟨Nat.eq_of_mul_eq_mul_left h ?_,e,z⟩
    rw [Nat.mul_add,Nat.mul_one]
    omega
  · have small : t%d+1<d := by omega
    rw [Nat.mod_eq_of_lt small] at e
    left
    exact ⟨Nat.eq_of_mul_eq_mul_left h (by omega),e,small⟩

theorem regularCost (s d t q r b : ℕ) (h : d=b+r+2) (e : t=d*q+r) :
    cost s d (t+1) q (r+1)=cost s d t q r + (2*((s+t+q)+b)+7) := by
  unfold cost
  rw [e,h]
  ring

theorem resetCost (s a t q : ℕ) (e : t=(a+1)*q+a) :
    cost s (a+1) (t+1) (q+1) 0 =
    cost s (a+1) t q a + (2*((s+t+q)+a)+11) := by
  unfold cost
  rw [e]
  cases q <;> simp only [Nat.add_sub_cancel] <;> ring

def before (s d t : ℕ) (l r : Bits) :=
  ring s (d-1) 1 (pad true t l) (pad false (t/d) r)

def after (s d t : ℕ) (l r : Bits) :=
  ring (s+t+t/d) (d-1-t%d) (t%d+1) l r

/-- Exactly one fresh zero per completed turn, arbitrary tails outside. -/
theorem divide (s d t : ℕ) (h : 0<d) (l r : Bits) :
    Run (time s d t) (before s d t l r) (after s d t l r) := by
  induction t generalizing l r with
  | zero =>
    simp [time,cost,before,after]
    rfl
  | succ t ih =>
    have base : t=d*(t/d)+t%d := by rw [Nat.add_comm, Nat.mod_add_div]
    unfold time before after at *
    rw [← pad_append true t]
    rcases quores t d h with ⟨q,digit,big⟩|⟨q,digit,big⟩
    · rw [q,digit]
      obtain ⟨b,hb⟩ : ∃ b, d=b+t%d+2 := ⟨d-t%d-2, by omega⟩
      have first := ih (true::l) r
      rw [show d-1-t%d=b+1 by omega] at first
      rw [regularCost _ _ _ _ _ _ hb base,
          show s+(t+1)+t/d=s+t+t/d+1 by omega,
          show d-1-(t%d+1)=b by omega]
      exact first.join (advance _ _ _ _ _)
    · rw [q,digit,← pad_append false (t/d)]
      have first := ih (true::l) (false::r)
      rw [show d-1-t%d=0 by omega] at first
      have a : t=(t%d+1)*(t/d)+t%d := by rw [big];exact base
      have clk := resetCost s (t%d) t (t/d) a
      rw [big] at clk
      rw [clk,show s+(t+1)+(t/d+1)=s+t+t/d+2 by omega,
          show d-1-0=t%d by omega]
      exact first.join (wrap _ _ _ _)

theorem halt (s d t : ℕ) (h : 0<d) (l r : Bits) :
    Stops go (before s d t (false::l) r) (time s d t) :=
  ⟨_,divide s d t h (false::l) r,rfl⟩
end Slide6
#print axioms Slide6.divide
#print axioms Slide6.halt
