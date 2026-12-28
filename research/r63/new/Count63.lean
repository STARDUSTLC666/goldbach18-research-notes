import Cost63
/-! The efficient evaluator need never construct the witness list below. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace Goldbach18.Graph63
open Finset Masks61

abbrev Quad := Digit × Digit × Digit × Digit

variable (A : Net) (G K L M : List Digit)

def picksL (g k : Digit) (u v : ℕ) : List Quad :=
  L.flatMap fun l => if u.testBit l.val then
    (M.filter fun m => (v &&& A.lm l).testBit m.val).map fun m => (g,k,l,m)
  else []

def picksK (g : Digit) (x y z : ℕ) : List Quad :=
  K.flatMap fun k => if x.testBit k.val then
    picksL A L M g k (y &&& A.kl k) (z &&& A.km k) else []

def picks : List Quad :=
  G.flatMap fun g => picksK A K L M g (A.gk g) (A.gl g) (A.gm g)

lemma lengthL (g k : Digit) (u v : ℕ) :
    (picksL A L M g k u v).length=countL A L M u v := by
  induction L with
  | nil => rfl
  | cons l L ih =>
    rw [picksL,List.flatMap_cons,List.length_append,countL,List.map_cons,List.sum_cons]
    congr 1
    · split <;> simp only [List.length_map,forceNat_eq,bits_eq,List.length_nil]

lemma lengthK (g : Digit) (x y z : ℕ) :
    (picksK A K L M g x y z).length=countK A K L M x y z := by
  induction K with
  | nil => rfl
  | cons k K ih =>
    rw [picksK,List.flatMap_cons,List.length_append,countK,List.map_cons,List.sum_cons]
    congr 1
    · split <;> simp [forceNat_eq,lengthL]

lemma length : (picks A G K L M).length=cost A G K L M := by
  induction G with
  | nil => rfl
  | cons g G ih =>
    rw [picks,List.flatMap_cons,List.length_append,cost,List.map_cons,List.sum_cons,lengthK]
    exact congrArg (_+·) ih

theorem contains {g k l m : Digit} (h : g ∈ G ∧ k ∈ K ∧ l ∈ L ∧ m ∈ M ∧ Good A g k l m) :
    (g,k,l,m) ∈ picks A G K L M := by
  obtain ⟨hg,hk,hl,hm,gk,gl,gm,kl,km,lm⟩ := h
  apply List.mem_flatMap.mpr
  refine ⟨g,hg,?_⟩
  apply List.mem_flatMap.mpr
  refine ⟨k,hk,?_⟩
  rw [ite_eq_left gk]
  apply List.mem_flatMap.mpr
  refine ⟨l,hl,?_⟩
  rw [ite_eq_left (by simp [Nat.testBit_and,gl,kl])]
  exact List.mem_map.mpr ⟨m,List.mem_filter.mpr ⟨hm,by simp [Nat.testBit_and,gm,km,lm]⟩,rfl⟩

theorem bound (T : Finset (Digit × Digit × Digit × Digit))
    (h : ∀ g k l m, (g,k,l,m) ∈ T → g ∈ G ∧ k ∈ K ∧ l ∈ L ∧ m ∈ M ∧ Good A g k l m) :
    T.card ≤ cost A G K L M := by
  rw [←length]
  refine (card_le_card ?_).trans (List.toFinset_card_le _)
  rintro ⟨g,k,l,m⟩ t
  exact List.mem_toFinset.mpr (contains A G K L M (h g k l m t))

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.length
#print axioms Goldbach18.Graph63.contains
#print axioms Goldbach18.Graph63.bound
