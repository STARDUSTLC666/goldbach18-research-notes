import FlowLogic62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


namespace Sparse
open Finset

def ok (c : ℤ) (t i : ℕ) := sample c (t+2*i)=sequence i
instance (c : ℤ) (t i : ℕ) : Decidable (ok c t i) := by unfold ok;infer_instance

theorem witness0 : ∀ i ∈ List.range 32, i≠0 → ok 0 60 i := by decide +kernel
theorem witness31 : ∀ i ∈ List.range 32, i≠31 → ok (-1) 21 i := by decide +kernel
theorem witnessMid : ∀ i ∈ List.range 32, i=0 ∨ 2 < i → ok 12 136 i := by decide +kernel
theorem witnessLate : ∀ i ∈ List.range 32, i≤2 ∨ i=31 → ok 1 9 i := by decide +kernel
theorem mismatch :
    ¬ok 0 60 0 ∧ ¬ok (-1) 21 31 ∧ ¬ok 12 136 1 ∧ ¬ok 1 9 3 := by decide +kernel
theorem late : ∀ j ∈ List.range 31, 4≤j →
    let y := route (2*j-1)
    ok y.1 y.2 0 ∧ ok y.1 y.2 31 ∧ ok y.1 y.2 j ∧
    ¬ok y.1 y.2 3 ∧ ∀ i ∈ List.range 3, ok y.1 y.2 i := by decide +kernel

theorem agreeOn : Half c t ↔ ∀ i, i ≤ 31 → ok c t i := by
  constructor
  · intro x i l
    have z : Subword (along c t) 0 := sampled.mpr x
    rw [ok,sample_ok]
    rcases Nat.eq_zero_or_pos i with rfl|p
    · exact x.1
    rcases l.eq_or_lt with rfl|e
    · exact x.2.2.2
    have b := z.2.1 i p (by omega)
    rw [zero_add,along] at b
    rw [b,sequence,decide_eq_decide]
    omega
  intro x
  have h (i) (l : i≤31) : Flow41.square (t+2*i) c=sequence i := by rw [←sample_ok];exact x i l
  exact ⟨h 0 (by decide),h 1 (by decide),h 3 (by decide),h 31 le_rfl⟩

theorem choose (a : 1 ≤ i) (b : i≤2)
    (z : Flow41.square t c=false) (one : Flow41.square (t+2*i) c=true)
    (off : Flow41.square (t+6) c=false) (last : Flow41.square (t+62) c=true) :
    Half c t := by
  refine ⟨z,?_,off,last⟩
  obtain ⟨n,h,k,u⟩ := first_rise z one
  have short : n+4 < t+6 := by
    by_contra! o
    rw [hold_four u _ (by omega) o] at off
    contradiction
  exact hold_four u _ (by omega) (by omega)

end Sparse
end New18.Room.Flow62
#print axioms New18.Room.Flow62.Sparse.late
#print axioms New18.Room.Flow62.Sparse.agreeOn
#print axioms New18.Room.Flow62.Sparse.choose
