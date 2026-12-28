import Result65Count
/-! An optional last step, conditional on two independent behavioral
proofs excluding every set bit left at the three-change stage. -/
set_option autoImplicit false
set_option maxHeartbeats 600000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

def Rejects (s : Start) (R : Rows) : Prop :=
  ∀ {w : Word} {z : Fin 18}, w ∈ space (plan s true true) →
    (∃ u ∈ R, Join63.proj w=u.1 ∧ u.2.testBit (w 34).val=true) → ¬Valid (machine w) 14 z

open scoped Classical in
structure Exhausted : Prop where
  need : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w ∈ branch nets .all
  forceFour : ∀ {w : Word} {z : Fin 18}, w ∈ Four62.«universe» → Valid (machine w) 14 z →
    w 12≠59 ∧ w 20≠64 ∧ w 22≠56 ∧ w 24≠56
  noThree : ∀ {w : Word}, w ∈ Four62.«universe» →
    w 12=59 ∨ w 20=64 ∨ w 22=56 ∨ w 24=56 → ∀ a z, ¬Spec (machine w) a 14 z
  survivors : ((branch nets .all).image machine).card=17404203
  ruledOut : ((Four62.«universe» \ branch nets .all).image machine).card=4157137224
  bad : ∀ M ∈ (Four62.«universe» \ branch nets .all).image machine, ∀ a z, ¬Spec M a 14 z

theorem exhaust {A B : Rows} {m : ℕ} (r : Report A B m)
    (f : Rejects .fast A) (g : Rejects .mid B) : Exhausted := by
  classical
  have need {w : Word} {z : Fin 18} (h : w ∈ Four62.«universe»)
      (v : Valid (machine w) 14 z) : w ∈ branch nets .all := by
    rcases mem_union.mp (r.need h v) with x|x
    · rcases mem_union.mp x with p|p
      · obtain ⟨i,j⟩ := entry.mp p
        exact False.elim (f i j v)
      obtain ⟨i,j⟩ := entry.mp p
      exact False.elim (g i j v)
    exact x
  have force {w : Word} {z : Fin 18} (h : w ∈ Four62.«universe»)
      (v : Valid (machine w) 14 z) : w 12≠59 ∧ w 20≠64 ∧ w 22≠56 ∧ w 24≠56 := by
    have p := need h v
    exact ⟨(label nets p).1,(label nets p).2,changedLM nets (mem_union.mpr (.inr p))⟩
  refine ⟨@need,@force,?_,r.fourMachines,?_,?_⟩
  · intro w h q a z v
    obtain ⟨i,j,k,l⟩ := force h (valid v)
    exact q.elim i fun e => e.elim j fun b => b.elim k l
  · rw [card_image_of_injective _ faithful,card_sdiff_of_subset (branchIn nets .all),
      Four62.size,r.four]
  intro M q a z v
  obtain ⟨w,t,rfl⟩ := mem_image.mp q
  obtain ⟨h,b⟩ := mem_sdiff.mp t
  exact b (need h (valid v))

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.exhaust
