import WireReader56
/-! A normal form: order of the six other names, return index and
one independent left exit for each of the three rejecting slots. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace Goldbach18.Wire56
open Port56 Port56Tail
abbrev Perm6 := Equiv.Perm (Fin 6)
abbrev Flags := Z → Bool
abbrev Layout := Perm6 × Z × Flags

def rename (p : Perm6) : Equiv.Perm I := Equiv.Perm.decomposeFin.symm (0,p)
def dest (z : Z) : I := ⟨2*z.val+2,by omega⟩
def exitCode (v : Bool) : Z := if v then 1 else 2
def paint (h : Flags) (i : I) : Z :=
  if i=2 then exitCode (h 0) else if i=4 then exitCode (h 1)
  else if i=6 then exitCode (h 2) else 0

def wire (y : Layout) : Raw :=
  let σ := rename y.1
  (fun i => σ (Kit.next (dest y.2.1) (σ.symm i)),fun i => paint y.2.2 (σ.symm i))

theorem paint_at (h : Flags) (z : Z) : paint h (dest z)=exitCode (h z) := by
  fin_cases z <;> rfl

theorem follow (y : Layout) (i : I) :
    (wire y).1 (rename y.1 i)=rename y.1 (Kit.next (dest y.2.1) i) := by simp [wire]
theorem label (y : Layout) (i : I) :
    (wire y).2 (rename y.1 i)=paint y.2.2 i := by simp [wire]

theorem track (y : Layout) (n : ℕ) :
    path (wire y) n=rename y.1 (Kit.cell (dest y.2.1) n) := by
  induction n with
  | zero => rw [zero,Kit.cell];exact (Equiv.Perm.decomposeFin_symm_apply_zero 0 _).symm
  | succ n ih => rw [step_eq,ih,follow,Kit.cell]

theorem visit (y : Layout) (i : I) : path (wire y) i.val=rename y.1 i := by
  rw [track]
  apply congrArg
  fin_cases i <;> rfl

theorem last (y : Layout) : path (wire y) 7=rename y.1 (dest y.2.1) := by
  rw [track];rfl

theorem paint_zero (b : Flags) (i : I) :
    paint b i=0 ↔ i.val=0 ∨ i.val=1 ∨ i.val=3 ∨ i.val=5 := by
  fin_cases i <;> simp [paint,exitCode] <;> split <;> decide

theorem valid (y : Layout) : Nine (plug (wire y)) := by
  apply (answers _).mpr
  intro i
  rw [track,label,paint_zero]
  suffices ∀ t : Z, ∀ j : Fin 8, (let a := (Kit.cell (dest t) j.val).val
      a=0 ∨ a=1 ∨ a=3 ∨ a=5) ↔ (j.val+2).Prime from this _ _
  decide +kernel

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.visit
#print axioms Goldbach18.Wire56.valid
