import HeadPrime
/-! Concrete target for the next one-bit test. The only primality
checks here concern the two summands of 540000012 itself. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
set_option maxRecDepth 9000
namespace New18.Head

private theorem small_prime {n : ℕ} (l : 2≤n) (u : n<16643*16643)
    (h : ∀ i j : Fin 129, n%(2+129*i.val+j.val)≠0) : n.Prime := by
  apply Nat.prime_def_le_sqrt.mpr
  refine ⟨l,fun m p q w => ?_⟩
  have b : n.sqrt<16643 := Nat.sqrt_lt.mpr u
  have z := h ⟨(m-2)/129,by omega⟩ ⟨(m-2)%129,by omega⟩
  dsimp only at z
  rw [show 2+129*((m-2)/129)+(m-2)%129=m by omega] at z
  exact z (Nat.mod_eq_zero_of_dvd w)

theorem central_pair : Represents 540000012 :=
  ⟨269999971,270000041,
    small_prime (by decide) (by decide) (by decide +kernel),
    small_prime (by decide) (by decide) (by decide +kernel),rfl⟩

theorem next_window :
    ink 4591651090305662985602332800043200000320000 270000006=false ↔
    ∀ n : ℕ, n%2=0 → 4≤n → n≤540000016 → Represents n := by
  have h : Tick.Prior 90000000 := fun _ l e b => finiteGB e b (by omega)
  have a := one_bit_prefix (p:=270000006) h (by decide) central_pair
  change endBit ((270000006:ℕ):ℤ)=false ↔ _
  rw [←a]
  exact ⟨fun f n e l b => f _ (by omega) e l,fun f n b e l => f _ e l (by omega)⟩
end New18.Head
#print axioms New18.Head.central_pair
#print axioms New18.Head.next_window
