import HalfWalk
/-! A compulsory split on parity. The cubic expressions are exact clocks
for the two first port visits from an unshortened trial. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem reduce (h : Bare P q c) (a b s : ℕ) (l r : Bits) :
    Go P (a+b+2) (atK q c a (b+1) s l r) (trial q c (a+b) s l r) := by
  unfold atK
  rw [pad_s]
  have e := R h.enterNext (c.z::ZeroStart.guard c s l)
    (pad c.v b ((!c.v)::trail c a r))
  have d := (e.chain (sweepR h.clear b _ _)).chain (R h.last _ _)
  have v := sweepR h.erase a ((!c.w)::pad (!c.w) b (c.w::c.z::ZeroStart.guard c s l)) ((!c.u)::r)
  rw [←pad_s,pad_merge,←Nat.add_assoc] at v
  exact (d.chain v).time (by omega)

theorem miss (h : Bare P q c) (e t : ℕ) (le : t ≤ e) (l r : Bits) :
    Go P ((t+1)*(2*e+10)) (trial q c (e+1) t l r) (trial q c e (t+1) l r) := by
  have a := arrive h (e+1) t (by omega) l r
  rw [show e+1-t=e-t+1 by omega] at a
  have d := reduce h t (e-t) (t+1) l r
  rw [Nat.add_sub_of_le le] at d
  exact (a.chain d).time (by ring)

/-- The outer part of the search can be entered at any valid trial depth. -/
theorem prefixTime (h : Bare P q c) (e t : ℕ) (le : t ≤ e+1) (l r : Bits) :
    ∃ T, 3*T=t*(t+1)*(3*e+t+14) ∧
      Go P T (probe q c (e+t+2) l r) (trial q c e t l r) := by
  induction t generalizing e with
  | zero => exact ⟨0,by simp,by simp [probe];rfl⟩
  | succ t ih =>
    obtain ⟨T,b,a⟩ := ih (e+1) (by omega)
    rw [show e+1+t=e+(t+1) by omega] at a
    exact ⟨_,by rw [Nat.mul_add,b];ring,a.chain (miss h e t (by omega) l r)⟩

def oddEnd (q : Labels σ) (c : Code) (k : ℕ) (l r : Bits) : Zipper σ :=
  ⟨q.m,pad (!c.z) k (c.z::(!c.x)::l),c.w::trail c k r⟩
def evenEnd (q : Labels σ) (c : Code) (k : ℕ) (l r : Bits) : Zipper σ :=
  atK q c (k-1) 0 k l r

theorem wrap (h : Bare P q c) (e : ℕ) (l r : Bits) :
    Go P (e+4+e*(2*e+7)+(1+(e+1)+1)+1) (trial q c e (e+1) l r)
      (oddEnd q c (e+1) l r) := by
  have b := straight h e e 1 le_rfl l r
  rw [Nat.add_comm 1 e,Nat.sub_self] at b
  have a := b.chain (depart h e 0 (e+1) 0 l r)
  unfold forward at a
  unfold oddEnd trail
  rw [pad_s c.u]
  exact a.chain (L h.turn _ _)

def Eclock (k : ℕ) := k*(2*k+1)*(2*k+5)/3
def Oclock (k : ℕ) := (4*k^3+21*k^2+26*k+3)/3

theorem evenTime (h : Bare P q c) (k : ℕ) (pos : 1 ≤ k) (l r : Bits) :
    Go P (Eclock k) (probe q c (2*k) l r) (evenEnd q c k l r) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le pos
  rw [Nat.add_comm 1 e]
  obtain ⟨T,b,a⟩ := prefixTime h e e (by omega) l r
  have v := arrive h e e le_rfl l r
  rw [Nat.sub_self] at v
  rw [show 2*(e+1)=e+e+2 by omega]
  apply (a.chain v).time
  unfold Eclock
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 3)
  rw [Nat.add_mul T,Nat.mul_comm T,b];ring

theorem oddTime (h : Bare P q c) (k : ℕ) (pos : 1 ≤ k) (l r : Bits) :
    Go P (Oclock k) (probe q c (2*k+1) l r) (oddEnd q c k l r) := by
  obtain ⟨e,rfl⟩ := Nat.exists_eq_add_of_le pos
  rw [Nat.add_comm 1 e]
  obtain ⟨T,b,a⟩ := prefixTime h e (e+1) le_rfl l r
  rw [show 2*(e+1)+1=e+(e+1)+2 by omega]
  apply (a.chain (wrap h e l r)).time
  unfold Oclock
  symm
  apply Nat.div_eq_of_eq_mul_left (by decide : 0 < 3)
  rw [Nat.add_mul T,Nat.mul_comm T,b];ring

end TM103.Half
#print axioms TM103.Half.evenTime
#print axioms TM103.Half.oddTime
