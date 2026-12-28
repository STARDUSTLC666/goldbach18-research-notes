import KitRule56
/-! The seven free transition rows realize every seven-state unary
chain followed by a cycle. The label vector is arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace Goldbach18.Port56.Kit
variable {s : Fin 7} {bits : Fin 7 → Bool} {i j : ℕ}

def next (s b : Fin 7) : Fin 7 :=
  if h : b.val+1 < 7 then ⟨b.val+1,h⟩ else s

def cell (s : Fin 7) : ℕ → Fin 7
  | 0 => 0
  | n+1 => next s (cell s n)

def index (j : ℕ) : Fin 7 :=
  ⟨(if j<9 then j-6 else j-7)%7,Nat.mod_lt _ (by decide)⟩

def rows (s : Fin 7) (bits : Fin 7 → Bool) : Plug := fun j =>
  (if bits (index j) then some (false,true,14) else some (false,false,2),
    some (true,true,names (next s (index j))))

def realize (s : Fin 7) (bits : Fin 7 → Bool) : Reader (rows s bits) 7 :=
  Goldbach18.Port56.direct _ names 0 (next s) bits rfl
    (by intro i;fin_cases i <;> rfl)
    (by intro i;fin_cases i <;> rfl)

theorem slot_eq (s : Fin 7) (bits : Fin 7 → Bool) (n : ℕ) :
    (realize s bits).slot n = cell s n := by
  induction n with
  | zero => rfl
  | succ n ih => exact congrArg (next s) ih

theorem origin (s : Fin 7) (bits : Fin 7 → Bool) (h : bits 0=true) :
    run (board (rows s bits)) (blank 5) 32=some (pair 14 2 2) := by
  apply boot32
  change (if bits 0 then some (false,true,14) else some (false,false,2) : Option (Move 18)) = _
  rw [ite_eq_left h]

theorem bounds (s : Fin 7) (n : ℕ) :
    min n s.val ≤ (cell s n).val ∧ (cell s n).val ≤ n := by
  induction n with
  | zero => exact ⟨le_rfl,le_rfl⟩
  | succ n ih =>
    rw [cell,next]
    split
    · change min (n+1) s.val ≤ (cell s n).val+1 ∧ (cell s n).val+1 ≤ n+1
      omega
    omega

theorem residue (s : Fin 7) (n : ℕ) :
    (cell s n).val ≡ n [MOD (7-s.val)] := by
  induction n with
  | zero => rfl
  | succ n ih =>
    apply Nat.ModEq.trans _ (ih.add_right 1)
    rw [cell,next]
    split
    · exact Nat.ModEq.refl _
    have last : (cell s n).val+1=7 := by omega
    rw [last]
    exact (Nat.modEq_iff_dvd' (show s.val≤7 by omega)).mpr (dvd_refl _)

theorem same_slot (lo : 2 ≤ i) (lt : i < j)
    (h : cell s (i-2)=cell s (j-2)) :
    9-(7-s.val) ≤ i ∧ 7-s.val ∣ j-i := by
  have a := bounds s (i-2)
  have b := bounds s (j-2)
  have u := residue s (i-2)
  rw [h] at a u
  have dv := (Nat.modEq_iff_dvd' (show i-2≤j-2 by omega)).mp
    (u.symm.trans (residue s (j-2)))
  rw [show j-2-(i-2)=j-i by omega] at dv
  exact ⟨by omega,dv⟩

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.same_slot
#print axioms Goldbach18.Port56.Kit.origin
