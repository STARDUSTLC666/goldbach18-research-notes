import Whole62
import Eliminate62
/-! In the four-position search, at least three of the four old
instructions must be replaced. R0 stays free at both extra bases. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 3500
namespace Goldbach18.Four62
open Masks61 Change62 Cross49
variable {w : Word} {s : Start} {z : Fin 18}

lemma originals (s : Start) :
    digit (template s) 12=59 ∧ digit (template s) 20=64 ∧
    digit (template s) 22=56 ∧ digit (template s) 24=56 := by
  cases s <;> decide +kernel

lemma shrink (h : w ∈ space (plan s true true)) (g : w 12=59) (k : w 20=64) :
    w ∈ space (plan s false true) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases a : i.val=12
  · have e : i=12 := Fin.ext a
    subst i
    have e' : plan s false true 12=some 59 := by cases s <;> decide +kernel
    simp [options,e',g]
  by_cases b : i.val=20
  · have e : i=20 := Fin.ext b
    subst i
    have e' : plan s false true 20=some 64 := by cases s <;> decide +kernel
    simp [options,e',k]
  have e : plan s false true i=plan s true true i := by simp [plan,a,b]
  simpa only [options,e] using Fintype.mem_piFinset.mp h i

lemma lm {B : Allow} (p : Pass B w) (r : (56:Digit) ∉ B.l ∧ (56:Digit) ∉ B.m) :
    w 22≠56 ∧ w 24≠56 :=
  ⟨fun eq => r.1 (eq ▸ p.2.2.1),fun eq => r.2 (eq ▸ p.2.2.2)⟩

theorem three (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z) :
    w 22≠56 ∧ w 24≠56 ∧ (w 12≠59 ∨ w 20≠64) := by
  have q : w 12≠59 ∨ w 20≠64 := by
    by_contra! e
    exact noLM (s:=s) (w:=w) (z:=z) (shrink h e.1 e.2) v
  suffices p : w 22≠56 ∧ w 24≠56 from ⟨p.1,p.2,q⟩
  cases s with
  | one =>
    have p := passes (s:=.one) (w:=w) (t:=oneTests) h v oneCheck
    rw [oneExact] at p
    exact lm p (by decide +kernel)
  | fast =>
    have p := passes (s:=.fast) (w:=w) (t:=fastTests) h v fastCheck
    rw [fastExact] at p
    exact lm p (by decide +kernel)
  | mid =>
    have p := passes (s:=.mid) (w:=w) (t:=midTests) h v midCheck
    rw [midExact] at p
    exact lm p (by decide +kernel)

end Goldbach18.Four62
#print axioms Goldbach18.Four62.originals
#print axioms Goldbach18.Four62.shrink
#print axioms Goldbach18.Four62.three
