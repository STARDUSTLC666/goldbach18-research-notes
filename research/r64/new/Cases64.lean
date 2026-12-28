import Defs64
/-! Decode the exact filter for one base and branch. The graph on
the restricted lists need only constrain candidates in this branch. -/
set_option autoImplicit false
set_option maxHeartbeats 350000
set_option maxRecDepth 3200
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

abbrev Family := Start → Branch → Net

def part (s : Start) (b : Branch) (A : Net) :=
  Graph63.pack A (Count64.pool s b)

theorem partSize (s : Start) (b : Branch) (A : Net) :
    (part s b A).card = volume s b A := by
  have q : (Join63.mask s).g.Nodup ∧ (Join63.mask s).k.Nodup ∧
      (Join63.mask s).l.Nodup ∧ (Join63.mask s).m.Nodup := by
    cases s <;> decide +kernel
  exact Graph63.exactCount A (Count64.pool s b).g (Count64.pool s b).k (Count64.pool s b).l (Count64.pool s b).m
    (q.1.filter _) (q.2.1.filter _) q.2.2.1 q.2.2.2

def branch (F : Family) (b : Branch) : Finset Word :=
  Join63.selected (part .one b (F .one b)) (part .fast b (F .fast b))
    (part .mid b (F .mid b))

def weightTotal (F : Family) (b : Branch) : ℕ :=
  volume .one b (F .one b) + 73 * volume .fast b (F .fast b) +
    73 * volume .mid b (F .mid b)

theorem branchSize (F : Family) (b : Branch) :
    (branch F b).card=weightTotal F b := by
  rw [branch,Join63.exactCount,partSize,partSize,partSize]
  rfl

theorem branchIn (F : Family) (b : Branch) : branch F b ⊆ Four62.«universe» :=
  Graph63.subset (part .one b (F .one b)) (part .fast b (F .fast b))
    (part .mid b (F .mid b))

variable {s : Start} {b : Branch} {A : Net} {w : Word} {z : Fin 18}

theorem member :
    w ∈ Join63.accepted s (part s b A) ↔
      w ∈ space (plan s true true) ∧ Pass (Join63.mask s) w ∧
      InBranch b w ∧ Good A (w 12) (w 20) (w 22) (w 24) := by
  have p : Join63.proj w ∈ part s b A ↔
      Pass (Count64.pool s b) w ∧ Good A (w 12) (w 20) (w 22) (w 24) := by
    simp only [Join63.proj,part,pack,List.mem_toFinset,mem_picks,Pass,and_assoc]
  simp only [Join63.accepted,mem_filter,p,pass_iff,and_assoc]

theorem localFit (t : Fits s b A) (h : w ∈ space (plan s true true))
    (v : Valid (machine w) 14 z) (q : InBranch b w) :
    w ∈ Join63.accepted s (part s b A) :=
  (member (s:=s) (b:=b) (A:=A) (w:=w)).mpr
    ⟨h,(Join63.necessary (s:=s) (w:=w) h v).1,q,t h v q⟩

theorem label (F : Family) (u : w ∈ branch F b) : InBranch b w := by
  simp only [branch,Join63.selected,mem_union,member] at u
  rcases u with (x|x)|x <;> exact x.2.2.1

theorem needBranch (F : Family) (t : ∀ s b, Fits s b (F s b))
    (h : w ∈ Four62.«universe») (v : Valid (machine w) 14 z) (q : InBranch b w) :
    w ∈ branch F b := by
  simp only [branch,Join63.selected,mem_union]
  rcases mem_union.mp h with e|e
  · rcases mem_union.mp e with f|f
    · exact Or.inl (Or.inl (localFit (s:=.one) (w:=w) (b:=b) (A:=F .one b) (t .one b) f v q))
    exact Or.inl (Or.inr (localFit (s:=.fast) (w:=w) (b:=b) (A:=F .fast b) (t .fast b) f v q))
  exact Or.inr (localFit (s:=.mid) (w:=w) (b:=b) (A:=F .mid b) (t .mid b) e v q)

end Goldbach18.Count64
#print axioms Goldbach18.Count64.partSize
#print axioms Goldbach18.Count64.branchSize
#print axioms Goldbach18.Count64.branchIn
#print axioms Goldbach18.Count64.member
#print axioms Goldbach18.Count64.localFit
#print axioms Goldbach18.Count64.label
#print axioms Goldbach18.Count64.needBranch
