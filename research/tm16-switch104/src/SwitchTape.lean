import SwitchRank
/-! Decode every bit, in the integer coordinate system of the machine.
On a positive answer we write two blocks behind the head. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM104.Switch
open ZeroStart S

private theorem empty (k i : ℕ) : (pad false k []).getD i false=false := by
  induction k generalizing i with
  | zero => simp [pad]
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => rfl
    | succ i => simpa using ih i

private theorem singleBlock (n k i : ℕ) :
    (block n (pad false k [])).getD i false=true ↔ i<n := by
  induction n generalizing i with
  | zero =>
    change (pad false (k+1) []).getD i false=true ↔ i<0
    rw [empty];simp
  | succ n ih =>
    unfold block
    rw [pad_s]
    cases i with
    | zero => simp
    | succ i => simpa [block] using ih i

private theorem bothBlocks (a b i : ℕ) :
    (block a (block b [false])).getD i false=true ↔ i < a ∨ (a < i ∧ i ≤ a+b) := by
  induction a generalizing i with
  | zero =>
    cases i with
    | zero => simp [block,pad]
    | succ i =>
      change (block b (pad false 1 [])).getD i false=true ↔ _
      rw [singleBlock]
      omega
  | succ a ih =>
    unfold block
    rw [pad_s]
    cases i with
    | zero => simp
    | succ i =>
      change (block a (block b [false])).getD i false=true ↔ _
      rw [ih]
      omega

variable {m : Mode} {n p q : ℕ}

theorem exactYes (a : best n p q) (i : ℤ) :
    (view m (printed p q)).2 i=true ↔
      (-(n:ℤ)-2 ≤ i ∧ i ≤ -(q:ℤ)-4) ∨ (-(q:ℤ)-2 ≤ i ∧ i ≤ -4) := by
  have h := a.2.2.1
  have hp := a.1.two_le
  have hq := a.2.1.two_le
  cases i with
  | ofNat j =>
    change (pad false 2 []).getD j false=true ↔ _
    rw [empty,Int.ofNat_eq_natCast];simp only [Bool.false_eq_true,false_iff];omega
  | negSucc j =>
    change (false::false::false::block (q-1) (block (p-1) [false])).getD j false=true ↔ _
    iterate 3
      cases j
      · change false=true ↔ _
        rw [Int.negSucc_eq];simp only [Bool.false_eq_true,false_iff]
        omega
      rename_i j
    change (block (q-1) (block (p-1) [false])).getD j false=true ↔ _
    rw [bothBlocks,Int.negSucc_eq];omega

theorem exactNo (h : 4 ≤ n) (i : ℤ) :
    (view m (exhausted n)).2 i=true ↔ 2 ≤ i ∧ i < (n:ℤ) := by
  cases i with
  | negSucc j =>
    change (pad false 3 []).getD j false=true ↔ _
    rw [empty,Int.negSucc_eq];simp only [Bool.false_eq_true,false_iff];omega
  | ofNat j =>
    iterate 2
      cases j
      · change false=true ↔ _
        rw [Int.ofNat_eq_natCast];simp only [Bool.false_eq_true,false_iff]
        omega
      rename_i j
    change (block (n-3+1) (pad false 2 [])).getD j false=true ↔ _
    rw [singleBlock,Int.ofNat_eq_natCast];omega

end TM104.Switch
#print axioms TM104.Switch.exactYes
#print axioms TM104.Switch.exactNo
