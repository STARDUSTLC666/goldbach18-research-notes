import Emit
import Exclude174
/-! Sharp state counts for the 174 given moves. These restrictions do
not apply to a machine that chooses a different initialization. -/
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 12000000
namespace FlipBound
open ZeroStart

theorem noHole (m : Machine 17) (s : Fin 17) (h : matches174 m s=true) :
    ¬∃ u b, m u b=none := by
  obtain ⟨q,_,c⟩ := toSeq m 174 17 (seed s) h bitOK
  exact fun missing => exclude (q:=q) (m:=m) c missing

/-- Embed a smaller control set and leave all unused rows undefined. -/
def embed {n : ℕ} (h : n ≤ 16) (x : Fin n) : Fin 17 := ⟨x.val,by omega⟩
def padTable {n : ℕ} (h : n ≤ 16) (m : Machine n) : Machine 17 :=
  fun s b => if v : s.val < n then
    (m ⟨s.val,v⟩ b).map fun a => (a.1,a.2.1,embed h a.2.2)
  else none

theorem tooFew {n : ℕ} (lt : n ≤ 16) (m : Machine n) (s : Fin n) :
    matches174 m s=false := by
  by_contra! bad
  have h : matches174 m s=true := by simpa using bad
  obtain ⟨q,_,c⟩ := toSeq m 174 17 (seed s) h bitOK
  have lifted : Consistent (padTable lt m) (fun i => embed lt (q i)) := by
    intro i lo hi
    change padTable lt m (embed lt (q i)) (readBit i)=_
    simp [padTable,embed,(q i).isLt,c i lo hi]
  apply exclude lifted
  exact ⟨16,false,by simp [padTable,show ¬(16:ℕ)<n by omega]⟩

theorem bounds {n : ℕ} (m : Machine n) (s : Fin n) (h : matches174 m s=true) :
    17 ≤ n ∧ ((∃ u b,m u b=none) → 18 ≤ n) := by
  have lb : 17 ≤ n := by
    by_contra! lt
    have e := tooFew (by omega : n ≤ 16) m s
    rw [h] at e
    contradiction
  refine ⟨lb,?_⟩
  intro hole
  by_contra! k
  have eq : n=17 := by omega
  subst n
  exact noHole m s h hole

def actual18 : Machine 18 := fun s b =>
  let row := TM100.Flip.machine s
  if b then row.2 else row.1

theorem sharp :
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n),matches174 m s=true} 17 ∧
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n),matches174 m s=true ∧
      ∃ u b,m u b=none} 18 := by
  constructor
  · refine ⟨⟨witness17,0,achieved⟩,?_⟩
    rintro n ⟨m,s,h⟩
    exact (bounds m s h).1
  · refine ⟨⟨actual18,0,?_,17,false,rfl⟩,?_⟩
    · decide +kernel
    rintro n ⟨m,s,h,hole⟩
    exact (bounds m s h).2 hole

end FlipBound
#print axioms FlipBound.noHole
#print axioms FlipBound.sharp
