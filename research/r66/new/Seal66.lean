import Grid66
set_option autoImplicit false
set_option maxHeartbeats 680000
set_option maxRecDepth 20000
namespace Goldbach18.Sets66
open Cross49 Masks61 RMask64 Graph63 Four62 Count64
lemma tailHit {g k l m : Digit} (h : (escape g k).testBit (pos l m)=true) :
    (g,k,l,m) ∈ tail6 := by
  unfold escape at h
  obtain ⟨⟨a,b,c,d⟩,i,q⟩ := hit.mp h
  split at q
  case isFalse => simp at q
  next u =>
    obtain ⟨r,t⟩ := matchBand (l:=l) (m:=m) (a:=some c) (b:=some d) q
    have ea : a=g := u.1
    have eb : b=k := u.2
    have ec : c=l := of_decide_eq_true r
    have ed : d=m := of_decide_eq_true t
    rwa [←ea,←eb,←ec,←ed]

theorem ends {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true))
    (v : Valid (machine w) 14 z) : RMask64.row w ∉ tail6 := by
  intro m
  simp only [tail6,List.mem_cons,List.not_mem_nil,or_false] at m
  rcases m with a|a|a|a|a|a
  · exact Weave66.bad (w:=w) h a v
  · exact Binary66.bad (s:=.one) (w:=w) h a v
  all_goals simp only [RMask64.row,Prod.mk.injEq] at a
  · exact Counter66.exclude (s:=.one) (w:=w) h a.1 a.2.2.2 (.inl a.2.1) v
  · exact Counter66.exclude (s:=.one) (w:=w) h a.1 a.2.2.2 (.inl a.2.1) v
  · exact Counter66.exclude (s:=.one) (w:=w) h a.1 a.2.2.2 (.inl a.2.1) v
  · exact Counter66.exclude (s:=.one) (w:=w) h a.1 a.2.2.2 (.inr ⟨a.2.1,a.2.2.1⟩) v

lemma pull {u e d i : ℕ} (h : (u &&& (d ||| e)) = u)
    (a : u.testBit i = true) (b : d.testBit i = false) : e.testBit i = true := by
  have q := congrArg (fun x => Nat.testBit x i) h
  change (u &&& (d ||| e)).testBit i=u.testBit i at q
  rwa [Nat.testBit_and,Nat.testBit_or,a,b,Bool.true_and,Bool.false_or] at q

lemma coverAt {A : Net} {B : Allow} {D : Batch} {g k : Digit}
    (ok : fullCheck A B D=true) (a : g ∈ B.g) (b : k ∈ B.k)
    (e : (A.gk g).testBit k.val=true) :
    (live A B.l g k &&& (marksK (keepG D g) k ||| escape g k)) = live A B.l g k := by
  unfold fullCheck at ok
  have p := List.all_eq_true.mp ok g a
  have q := List.all_eq_true.mp p k b
  simp only [e,Bool.not_true,Bool.false_or,beq_iff_eq] at q
  exact q

lemma alive {A : Net} {ls : List Digit} {g k l m : Digit}
    (x : l ∈ ls) (q : Good A g k l m) :
    (live A ls g k).testBit (pos l m)=true := by
  obtain ⟨_,gl,gm,kl,km,lm⟩ := q
  unfold live
  apply hit.mpr
  refine ⟨l,x,?_⟩
  simp only [gl,kl,Bool.true_and,ite_true,sameBit,Nat.testBit_and,gm,km,lm]

theorem empty {A : Net} {B : Allow} {D : Batch} {w : Word} {z : Fin 18}
    (t : safe .one D=true) (ok : fullCheck A B D=true)
    (h : w ∈ space (plan .one true true)) (v : Valid (machine w) 14 z)
    (p : Pass B w) (q : Good A (w 12) (w 20) (w 22) (w 24)) : False := by
  have a := coverAt (g:=w 12) (k:=w 20) ok p.1 p.2.1 q.1
  have b := alive (g:=w 12) (k:=w 20) (l:=w 22) (m:=w 24) (ls:=B.l) p.2.2.1 q
  have c := backed (s:=.one) (w:=w) (z:=z) (D:=D) t h v
  have u := pull (i:=pos (w 22) (w 24)) a b c
  exact ends (w:=w) h v (tailHit (g:=w 12) (k:=w 20) (l:=w 22) (m:=w 24) u)

theorem closeOne {D : Batch} (t : safe .one D=true)
    (ok : fullCheck Cuts64.oneBaseNet (Count64.pool .one .all) D=true)
    {w : Word} {z : Fin 18} (h : w ∈ space (plan .one true true)) :
    ¬Valid (machine w) 14 z := by
  intro v
  have u : w ∈ Four62.«universe» := Finset.mem_union.mpr (.inl (Finset.mem_union.mpr (.inl h)))
  obtain ⟨g,k,_⟩ := Tree65.requireAll u v
  have f : InBranch .all w := ⟨g,k⟩
  have p := (Count64.pass_iff .one .all w).mpr ⟨(Join63.necessary (s:=.one) (w:=w) h v).1, f⟩
  exact empty (w:=w) (A:=Cuts64.oneBaseNet) (B:=Count64.pool .one .all) t ok h v p (Cuts64.oneBaseFits (w:=w) h v f)
end Goldbach18.Sets66
#print axioms Goldbach18.Sets66.tailHit
#print axioms Goldbach18.Sets66.ends
#print axioms Goldbach18.Sets66.empty
#print axioms Goldbach18.Sets66.closeOne
#print axioms Goldbach18.Sets66.pull
#print axioms Goldbach18.Sets66.coverAt
#print axioms Goldbach18.Sets66.alive
