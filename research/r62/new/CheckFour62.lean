import FourDefs62
import Cards62
import DriftCore62
/-! Single-instruction clauses when all four positions may vary. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 6000
namespace Goldbach18.Four62
open Cross49 Patch60 Masks61 Change62
deriving instance DecidableEq for Allow

structure Tests where
  g : List (Digit × Cert)
  k : List (Digit × Cert)
  l : List (Digit × Cert)
  m : List (Digit × Cert)

def pin4 (s : Start) (j : Slot) (a : Digit) : Plan :=
  fun i => if i=j then some a else plan s true true i

def inspect4 (s : Start) (j : Slot) (d : List (Digit × Cert)) :=
  d.all fun x => verify (pin4 s j x.1) x.2
def checks4 (s : Start) (t : Tests) :=
  inspect4 s 12 t.g && inspect4 s 20 t.k && inspect4 s 22 t.l && inspect4 s 24 t.m

def Tests.allowed (t : Tests) : Allow :=
  ⟨optionsLeft t.g,optionsLeft t.k,(optionsLeft t.l).filter (fun a => decide (a≠45)),
      (optionsLeft t.m).filter (fun a => decide (a≠49))⟩

variable {s : Start} {w : Word} {z : Fin 18}

lemma setOne (j : Slot) (h : w ∈ space (plan s true true)) :
    w ∈ space (pin4 s j (w j)) := by
  apply Fintype.mem_piFinset.mpr
  intro i
  by_cases e : i=j
  · subst i
    simp [options,pin4]
  have u := Fintype.mem_piFinset.mp h i
  simpa only [options,pin4,e,ite_false] using u

lemma stays (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z)
    {j : Slot} {d : List (Digit × Cert)} (u : inspect4 s j d=true) :
    w j ∈ optionsLeft d := by
  apply fresh
  intro c g
  unfold inspect4 at u
  exact sound (P:=pin4 s j (w j)) (w:=w) (setOne (s:=s) (w:=w) j h)
    c (List.all_eq_true.mp u (w j,c) g) v

lemma leftCases (s : Start) :
    Drift62.drift (machine (partialWord (pin4 s 22 45))) 7 2 17=true ∧
    Drift62.drift (machine (partialWord (pin4 s 24 49))) 5 2 13=true := by
  cases s <;> decide +kernel

theorem passes (h : w ∈ space (plan s true true)) (v : Valid (machine w) 14 z)
    {t : Tests} (u : checks4 s t=true) : Pass t.allowed w := by
  simp only [checks4,Bool.and_eq_true] at u
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := u
  refine ⟨stays h v a,stays h v b,List.mem_filter.mpr ⟨stays h v c,?_⟩,
    List.mem_filter.mpr ⟨stays h v d,?_⟩⟩
  · apply decide_eq_true
    intro eq
    have g := setOne (s:=s) (w:=w) 22 h
    rw [eq] at g
    exact Drift62.excluded (A:=machine (partialWord (pin4 s 22 45)))
      (M:=machine w) (e:=id) (z:=z) (p:=7) (q:=2) (n:=17)
      (covered g) (leftCases s).1 v
  apply decide_eq_true
  intro eq
  have g := setOne (s:=s) (w:=w) 24 h
  rw [eq] at g
  exact Drift62.excluded (A:=machine (partialWord (pin4 s 24 49)))
    (M:=machine w) (e:=id) (z:=z) (p:=5) (q:=2) (n:=13)
    (covered g) (leftCases s).2 v

end Goldbach18.Four62
#print axioms Goldbach18.Four62.stays
#print axioms Goldbach18.Four62.leftCases
#print axioms Goldbach18.Four62.passes
