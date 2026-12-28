import FlowDuration56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

def half (x : ℕ) := x.log2/2
def width (x : ℕ) := half x / 8192
def depth (x : ℕ) := width x * half (width x)

lemma half_bound (u : 0<x) : 2^(2*half x)≤x := by
  apply (Nat.pow_le_pow_right (show 0<(2:ℕ) by decide)
    (show 2*half x≤x.log2 by unfold half;omega)).trans (Nat.log2_self_le u.ne')

lemma half_small (u : 0<x) : half x≤x := by
  have := Nat.lt_two_pow_self (n:=2*half x)
  have := half_bound u
  omega

lemma enough (z : 65536≤x.log2) : 4≤width x ∧ 1≤half (width x) := by
  have y : 4≤width x := by unfold width half;omega
  have u : 2≤(width x).log2 := (Nat.le_log2 (by omega)).mpr y
  exact ⟨y,by unfold half;omega⟩

theorem parameters (z : 65536≤x.log2) :
    Scale x (depth x) (half x) (half (width x)) ∧
      1≤width x ∧ 128*width x≤half x ∧ width x≤depth x := by
  obtain ⟨p,q⟩ := enough z
  have a : 0<x := by by_contra! h;rw [show x=0 by omega] at z;revert z;decide
  have b := half_bound a
  have e := half_bound (show 0<width x by omega)
  have t := half_small (show 0<width x by omega)
  have d : 8192*width x≤half x := by unfold width;omega
  have f : width x≤depth x := Nat.le_mul_of_pos_right _ q
  refine ⟨⟨by omega,?_,b,e.trans f,?_⟩,by omega,by omega,f⟩
  · have l := Nat.lt_two_pow_self (n:=half x)
    rw [Nat.mul_comm 2 (half x),pow_mul,pow_two] at b
    unfold depth
    rw [←Nat.mul_assoc]
    exact (Nat.mul_le_mul (show 3*width x≤2^half x by omega)
      (show half (width x)≤2^half x by omega)).trans b
  unfold depth
  rw [←Nat.mul_assoc]
  exact Nat.mul_le_mul_right _ d

theorem above_log (B : ℕ) :
    ∃ M, ∀ x : ℕ, M≤x.log2 → B*x.log2≤depth x := by
  refine ⟨65536*2^(2*(32768*B)),?_⟩
  intro x h
  have y : 1≤2^(2*(32768*B)) := Nat.one_le_two_pow
  have l : 2^(2*(32768*B))≤width x := by unfold width half;omega
  have t : 2*(32768*B)≤(width x).log2 := (Nat.le_log2 (by omega)).mpr l
  have e : x.log2≤32768*width x := by unfold width half;omega
  have w : 32768*B≤half (width x) := by unfold half;omega
  unfold depth
  nlinarith only [Nat.mul_le_mul_left B e,Nat.mul_le_mul_left (width x) w]

theorem large_clock (z : 65536≤x.log2) (g : Good (3*x)) :
    4*Flow54.start (2*x) + 3*x^4*depth x ≤ 4*Flow54.start (3*x) :=
  payment (parameters z).1 g

theorem overtime (B : ℕ) : ∃ M, ∀ x : ℕ, M≤x.log2 → Good (3*x) →
    4*Flow54.start (2*x) + 3*x^4*(B*x.log2) ≤ 4*Flow54.start (3*x) := by
  obtain ⟨M,o⟩ := above_log B
  refine ⟨max M 65536,?_⟩
  intro x h g
  exact (Nat.add_le_add_left (Nat.mul_le_mul_left _ (o x (by omega))) _).trans
    (large_clock (by omega) g)

end New18.Room.Flow56
#print axioms New18.Room.Flow56.parameters
#print axioms New18.Room.Flow56.above_log
#print axioms New18.Room.Flow56.large_clock
#print axioms New18.Room.Flow56.overtime
