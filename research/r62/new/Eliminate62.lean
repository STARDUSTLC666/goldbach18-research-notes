import FastRows62
import MidRows62
import Single62
import Extend62
import Drift62
/-! Exhausting the R61 union with no bound on the number of steps
allowed by the rules. The entry state for numerical inputs is O. -/
set_option autoImplicit false
set_option maxHeartbeats 6800000
set_option maxRecDepth 12000
namespace Goldbach18.Change62
open Cross49 Masks61 Finset
variable {w : Word} {s : Start} {z : Fin 18}

theorem noGK (h : w ∈ space (plan s true false)) :
    ¬Valid (machine w) 14 z :=
  sound (P:=plan s true false) (w:=w) h (.meet 5 25 192 30 2 0)
    (by cases s <;> decide +kernel)

theorem noLM (h : w ∈ space (plan s false true)) :
    ¬Valid (machine w) 14 z := by
  intro v
  have a : w 22≠45 := fun q => Drift62.reject (s:=s) (w:=w) (z:=z) h q v
  cases s with
  | one =>
    have m := Book.restrict (B:=singleBook) (s:=.one) (w:=w) singleOK h v
    rw [singleList_eq] at m
    have q : ∀ u ∈ singleList, u.1=45 := by decide +kernel
    exact a (q (w 22,w 24) m)
  | fast =>
    have m := Book.restrict (B:=fastBook) (s:=.fast) (w:=w) fastOK h v
    rw [fastList_eq] at m
    have q := remain (s:=.fast) (w:=w) (D:=fastList) (E:=fastProofs) fastAudit h v a m
    rw [fastRows.2] at q
    exact List.not_mem_nil q
  | mid =>
    have m := Book.restrict (B:=midBook) (s:=.mid) (w:=w) midOK h v
    rw [midList_eq] at m
    have q := remain (s:=.mid) (w:=w) (D:=midList) (E:=midProofs) midAudit h v a m
    rw [midRows.2] at q
    rcases alternatives (key w) q with p|⟨l,b,r⟩
    · exact noPump (w:=w) (z:=z) h p v
    exact Extend62.reject (w:=w) (z:=z) h l b r v

theorem exhausted (h : w ∈ search) (z : Fin 18) : ¬Valid (machine w) 14 z := by
  have branch (s : Start) (c : w ∈ pool s) : ¬Valid (machine w) 14 z := by
    rcases mem_union.mp c with r|r
    · exact noGK (s:=s) (w:=w) r
    exact noLM (s:=s) (w:=w) r
  rcases mem_union.mp h with r|r
  · rcases mem_union.mp r with u|u
    · exact branch .one u
    exact branch .fast u
  exact branch .mid r

open scoped Classical in
theorem allTables :
    (search.image machine).card=1566579 ∧
    ∀ M ∈ search.image machine, ∀ a z, ¬ Spec M a 14 z := by
  refine ⟨(card_image_of_injective _ faithful).trans denominator,?_⟩
  intro M h a z r
  obtain ⟨w,g,rfl⟩ := mem_image.mp h
  exact exhausted g z (valid r)

end Goldbach18.Change62
#print axioms Goldbach18.Change62.noGK
#print axioms Goldbach18.Change62.noLM
#print axioms Goldbach18.Change62.exhausted
#print axioms Goldbach18.Change62.allTables
