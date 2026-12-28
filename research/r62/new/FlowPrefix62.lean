import FlowWatch60
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


def sample (c : ℤ) (t : ℕ) := cell (run step blank t) (c-pos t)

theorem sample_ok (c : ℤ) (t : ℕ) : sample c t=Flow41.square t c := by
  rw [sample,readout_at,show pos t+(c-pos t)=c by omega]
  rfl

def target (j : ℕ) := decide (1≤j ∧ j≤4 ∨ j=61)

def agrees (c : ℤ) (t i : ℕ) := sample c (t+i)=target i
instance (c : ℤ) (t i : ℕ) : Decidable (agrees c t i) := by unfold agrees;infer_instance

theorem witness0 : ∀ i ∈ List.range 62, i≠0 → agrees 0 60 i := by decide +kernel
theorem witness61 : ∀ i ∈ List.range 62, i≠61 → agrees (-1) 21 i := by decide +kernel
theorem witnessMid : ∀ i ∈ List.range 62, i=0 ∨ 4 < i → agrees 12 136 i := by decide +kernel
theorem witnessLate : ∀ i ∈ List.range 62, i≤4 ∨ i=61 → agrees 1 9 i := by decide +kernel

end New18.Room.Flow62
#print axioms New18.Room.Flow62.sample_ok
#print axioms New18.Room.Flow62.witness0
#print axioms New18.Room.Flow62.witness61
#print axioms New18.Room.Flow62.witnessMid
#print axioms New18.Room.Flow62.witnessLate
