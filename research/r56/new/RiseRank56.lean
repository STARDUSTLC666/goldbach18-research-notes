import RiseKeys56
/-! At most three terminal intervals intersect the entire input.
Only one of these can be split by the input separator. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Rise56
open Seed55 Seed56
variable {k : ℕ} {y : A k} {p q r s : ℕ} {i j : ℤ}

def index (y : A k) (r s : ℕ) (i : ℤ) : ℕ :=
  if i ≤ y.p then 0 else if i ≤ y.p+r+1 then 1
  else if i ≤ y.p+r+s+3 then 2 else 3

theorem idx_up (lt : i≤j) : index y r s i≤ index y r s j := by
  unfold index
  split_ifs <;> omega

theorem idx_eq (e : index y r s i=index y r s j) :
    region y r s i=region y r s j := by
  unfold index at e
  unfold region
  split_ifs at * <;> first | rfl | omega

def color4 (y : A k) (p r s : ℕ) (i : ℤ) :=
  index y r s i - index y r s 1 + if i≤(p:ℤ)+1 then 0 else 1

theorem limit (big : p+q<r+s) (hi : i≤(p:ℤ)+q+3) : color4 y p r s i < 4 := by
  unfold color4 index
  split_ifs <;> omega

theorem extract (lo : 1≤ i) (lt : i<j) (e : color4 y p r s i=color4 y p r s j) :
    region y r s i=region y r s j ∧ (j≤(p:ℤ)+1 ∨ (p:ℤ)+2 ≤ i) := by
  have := idx_up (y:=y) (r:=r) (s:=s) lo
  have := idx_up (y:=y) (r:=r) (s:=s) lt.le
  unfold color4 at e
  exact ⟨idx_eq (by split_ifs at e <;> omega),by split_ifs at e <;> omega⟩

end Goldbach18.Rise56
#print axioms Goldbach18.Rise56.limit
#print axioms Goldbach18.Rise56.extract
