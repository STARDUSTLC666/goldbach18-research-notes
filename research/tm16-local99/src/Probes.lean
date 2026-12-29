import Visits
/-! A lower bound for instantaneous testing of the nominal unary output.
The two probe offsets may be arbitrary integers. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart S

theorem readPad (k d i : ℕ) :
    (pad true k (pad false d [])).getD i false=true ↔ i<k := by
  induction k generalizing i with
  | zero =>
    change (pad false d []).getD i false=true ↔ _
    rw [pad,List.append_nil,SameBits.zeros d i]
    simp
  | succ k ih =>
    rw [pad_s]
    cases i with
    | zero => exact iff_of_true rfl (by omega)
    | succ i => simpa using ih i

theorem segment (k f : ℕ) (j : ℤ) :
    (view ⟨Q,pad true k (pad false 5 []),pad true f []⟩).2 j=true ↔
      -(k:ℤ) ≤ j ∧ j < (f:ℤ) := by
  cases j with
  | negSucc i =>
    change (pad true k (pad false 5 [])).getD i false=true ↔ _
    rw [readPad]
    omega
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl]
    change (pad true f (pad false 0 [])).getD i false=true ↔ _
    rw [readPad]
    omega

def matchAt (z : Zipper S) (j : ℤ) := (view z).2 j=(output 8).2 j

theorem shortMiss (j : ℤ) (h : ¬matchAt z83 j) : j = -4 ∨ j = -5 ∨ j = -6 := by
  by_contra e
  apply h
  apply Bool.eq_iff_iff.mpr
  change (view z83).2 j=true ↔ decide (2-(8:ℤ)≤j ∧ j≤1)=true
  rw [show (view z83).2 j=true ↔ _ from segment 3 2 j,decide_eq_true_eq]
  omega

theorem longMiss (j : ℤ) (h : ¬matchAt z1043 j) : j = -7 ∨ j = 2 ∨ j = 3 := by
  by_contra e
  apply h
  apply Bool.eq_iff_iff.mpr
  change (view z1043).2 j=true ↔ decide (2-(8:ℤ)≤j ∧ j≤1)=true
  rw [show (view z1043).2 j=true ↔ _ from segment 7 4 j,decide_eq_true_eq]
  omega

def collision (i j : ℤ) : Prop :=
  ∃ z, before z ∧ z.state=Q ∧ matchAt z i ∧ matchAt z j

theorem turn {i j : ℤ} (h : collision i j) : collision j i := by
  obtain ⟨z,b,q,u,v⟩ := h
  exact ⟨z,b,q,v,u⟩

theorem leftCollision (i j : ℤ) (h : ¬matchAt z83 i) : collision i j := by
  by_cases b : matchAt z1043 j
  · refine ⟨z1043,good1043,rfl,?_,b⟩
    rcases shortMiss i h with rfl|rfl|rfl <;> rfl
  rcases shortMiss i h with rfl|rfl|rfl <;>
    rcases longMiss j b with rfl|rfl|rfl <;>
    first | exact ⟨z202,good202,rfl,rfl,rfl⟩ | exact ⟨z450,good450,rfl,rfl,rfl⟩ |
      exact ⟨z855,good855,rfl,rfl,rfl⟩

theorem anyTwo (i j : ℤ) : collision i j := by
  by_cases a : matchAt z83 i
  · by_cases b : matchAt z83 j
    · exact ⟨z83,good83,rfl,a,b⟩
    exact turn (leftCollision j i b)
  exact leftCollision i j a

/-- The second probe may depend on the first result. State is free.
No timing or history is supplied. -/
def test (i : ℤ) (next : Bool → ℤ) (f : S → Bool → Bool → Bool) (x : Frame) :=
  f x.1 (x.2 i) (x.2 (next (x.2 i)))

theorem twoFail (i : ℤ) (next : Bool → ℤ) (f : S → Bool → Bool → Bool)
    (accept : test i next f (output 8)=true) :
    ∃ t x, trace t=some x ∧ (∀ j,j≤t → ¬Event j) ∧ test i next f x=true := by
  obtain ⟨z,⟨t,r,b⟩,q,a,c⟩ := anyTwo i (next ((output 8).2 i))
  refine ⟨t,view z,r,b,?_⟩
  unfold test
  rw [show (view z).1=Q from q,show (view z).2 i=_ from a,
      show (view z).2 (next ((output 8).2 i))=_ from c]
  exact accept

theorem threeSuffice {n : ℕ} (h : 8 ≤ n) : signal (output n) := by
  rw [←shape h]
  exact failureSignal _ h
end TM16.Bridge
#print axioms TM16.Bridge.twoFail
#print axioms TM16.Bridge.threeSuffice
