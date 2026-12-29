import Pivot16

/-!
# A graph obstruction independent of all writes and directions on P,Q,E,J

The surviving six state budget outside the merged core cannot host a
direct right trial, the original return graph and an actual halt.
The graph hypotheses specify successor labels only, except that E and
J must have different commands on 0. We assume no distinctness at all
between labels and allow arbitrary unused states.
-/
namespace TM16.Pivot
open ZeroStart TM16.CoreSize
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}
variable {d x p y e j o : σ}

def Arc (P : Rules σ) (s : σ) (b : Bool) (t : σ) :=
  ∃ w r, P s b = some (w,r,t)

/-- The label y denotes Q. -/
structure ReturnGraph (P : Rules σ) (d p y e j o : σ) : Prop where
  alive : P d true ≠ none
  p0 : Arc P p false y
  p1 : Arc P p true p
  y0 : Arc P y false e
  y1 : Arc P y true o
  e0 : Arc P e false j
  e1 : Arc P e true p
  j0 : Arc P j false j
  j1 : Arc P j true p
  asymm : P e false ≠ P j false
  stop : ∃ t, P o t = none

theorem Arc.sep {s t u v : σ} {b : Bool} (a : Arc P s b t) (f : Arc P u b v)
    (ne : t ≠ v) : s ≠ u := by
  obtain ⟨w,k,z⟩ := a
  obtain ⟨w',k',z'⟩ := f
  rintro rfl
  exact ne (congrArg (fun i => i.2.2) (Option.some.inj (z.symm.trans z')))

theorem Arc.liveAt {s t : σ} {b : Bool} (a : Arc P s b t) : P s b ≠ none := by
  obtain ⟨w,k,z⟩ := a
  rw [z]
  simp

theorem Arc.exterior {s t : σ} {b : Bool} (a : Arc P s b t)
    (h : Direct P q c d x) (z : external q t) (ne : d ≠ t) : external q s := by
  obtain ⟨w,k,act⟩ := a
  exact outside h act z ne

theorem fullSep {s : σ} (stop : ∃ t, P o t = none)
    (h0 : P s false ≠ none) (h1 : P s true ≠ none) : s ≠ o := by
  rintro rfl
  obtain ⟨t,ht⟩ := stop
  cases t
  · exact h0 ht
  · exact h1 ht

theorem externalHole (h : Direct P q c d x) (stop : ∃ t, P o t = none) :
    external q o := by
  obtain ⟨t,ht⟩ := stop
  intro tag eq
  obtain ⟨w,b,z,hz,_⟩ := edge h tag t
  rw [eq,hz] at ht
  contradiction

theorem budget [Fintype σ] (h : Core P q c) (extra : List σ)
    (distinct : extra.Nodup) (disjoint : ∀ s ∈ extra, external q s) :
    10 + extra.length ≤ Fintype.card σ := by
  let f := fun i : Fin 10 => port q (ix i.castSucc)
  have inj : Function.Injective f := by
    intro i j' eq
    rcases aliases h i.castSucc j'.castSucc eq with u | ⟨u,_⟩ | ⟨u,_⟩
    · exact Fin.ext (congrArg (@Fin.val 11) u)
    · have : i.val = 10 := congrArg (@Fin.val 11) u
      omega
    · have : j'.val = 10 := congrArg (@Fin.val 11) u
      omega
  have nd : (List.ofFn f ++ extra).Nodup := by
    refine List.nodup_append.mpr ⟨List.nodup_ofFn.mpr inj, distinct, ?_⟩
    intro s hs z he eq
    obtain ⟨i,rfl⟩ := List.mem_ofFn.mp hs
    exact disjoint z he _ eq.symm
  simpa only [List.length_append,List.length_ofFn] using nd.length_le_card

theorem entered (h : Direct P q c d x) (turn : turns P c.w x) :
    Arc P d false x ∧ Arc P x true q.b ∧ Arc P q.b false q.m := by
  have u := unary h turn
  exact ⟨⟨_,_,by simpa [u] using h.start⟩, ⟨_,_,by simpa [u] using h.digit⟩,
    ⟨false,false,by simpa [u,h.fold] using h.core.beginTrial⟩⟩

theorem thirteen [Fintype σ] (h : Direct P q c d x) (turn : turns P c.w x)
    (alive : P d true ≠ none) (stop : ∃ t, P o t = none) : 13 ≤ Fintype.card σ := by
  obtain ⟨d0,x1,_⟩ := entered h turn
  have dx := different h turn
  have do' := fullSep stop d0.liveAt alive
  have xo := fullSep stop (live turn) x1.liveAt
  apply budget h.core [d,x,o]
  · simp [dx,do',xo]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨dOut h turn,xOut h turn,externalHole h stop⟩

theorem seventeen [Fintype σ] (h : Direct P q c d x) (turn : turns P c.w x)
    (g : ReturnGraph P d p y e j o) : 17 ≤ Fintype.card σ := by
  obtain ⟨d0,x1,b0⟩ := entered h turn
  have dx := different h turn
  have do' := fullSep g.stop d0.liveAt g.alive
  have xo := fullSep g.stop (live turn) x1.liveAt
  have po := fullSep g.stop g.p0.liveAt g.p1.liveAt
  have yo := fullSep g.stop g.y0.liveAt g.y1.liveAt
  have eo := fullSep g.stop g.e0.liveAt g.e1.liveAt
  have jo := fullSep g.stop g.j0.liveAt g.j1.liveAt
  have outO := externalHole h g.stop
  have outY := g.y1.exterior h outO do'
  have bp := b0.sep g.p0 (Ne.symm (outY .m))
  have xp := x1.sep g.p1 bp
  have xy := x1.sep g.y1 (Ne.symm (outO .b))
  have xe := x1.sep g.e1 bp
  have xj := x1.sep g.j1 bp
  have dy := d0.sep g.y0 xe
  have dp := d0.sep g.p0 xy
  have de := d0.sep g.e0 xj
  have dj := d0.sep g.j0 xj
  have py := g.p1.sep g.y1 po
  have ye := g.y1.sep g.e1 po.symm
  have yj := g.y1.sep g.j1 po.symm
  have pe := g.p0.sep g.e0 yj
  have pj := g.p0.sep g.j0 yj
  have ej : e ≠ j := fun eq => g.asymm (by rw [eq])
  have outP := g.p0.exterior h outY dy
  have outE := g.e1.exterior h outP dp
  have outJ := g.j1.exterior h outP dp
  apply budget h.core [d,x,p,y,e,j,o]
  · simp [dx,dp,dy,de,dj,do',xp,xy,xe,xj,xo,py,pe,pj,po,ye,yj,yo,ej,eo,jo]
  · simp only [List.forall_mem_cons, List.not_mem_nil, false_implies,
      implies_true, and_true]
    exact ⟨dOut h turn,xOut h turn,outP,outY,outE,outJ,outO⟩

end TM16.Pivot
#print axioms TM16.Pivot.thirteen
#print axioms TM16.Pivot.seventeen
