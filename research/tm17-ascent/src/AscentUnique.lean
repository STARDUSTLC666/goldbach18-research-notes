import AscentRun
/-!
Uniqueness of the instruction table from its initial trace. The
selected observations are adapted from the coverage method of
CascadeCoverage. An extra cell per observation distinguishes the
two possible head movements even in the head-centred semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
namespace TM17.Ascent

def sample (s : Fin 17) (b : Bool) : ℕ × ℤ :=
  let t : (ℕ × ℤ) × (ℕ × ℤ) := match s with
  | 0 => ((0,-1),(77,0))
  | 1 => ((15,0),(14,-5))
  | 2 => ((8,0),(4,0))
  | 3 => ((23,0),(2956,3))
  | 4 => ((3,1),(2957,2))
  | 5 => ((173,-1),(12,1))
  | 6 => ((17,1),(48,0))
  | 7 => ((69,1),(18,0))
  | 8 => ((19,0),(10,0))
  | 9 => ((35,2),(34,0))
  | 10 => ((54,-1),(22,0))
  | 11 => ((61,2),(11,2))
  | 12 => ((13,2),(16,1))
  | 13 => ((157,-2),(55,2))
  | 14 => ((1,0),(33,0))
  | 15 => ((2,1),(9,-2))
  | _ => ((20,0),(21,-1))
  if b then t.2 else t.1

def applyMove (c : Config 17) (m : Move 17) : Config 17 :=
  (m.2.2,fun i =>
    let j := i+(if m.2.1 then (1 : ℤ) else -1)
    if j=0 then m.1 else c.2 j)

def separates (c : Config 17) (m : Move 17) (i : ℤ) : Bool :=
  let j := i+(if m.2.1 then (-1 : ℤ) else 1)
  decide (j≠0 ∧ (applyMove c m).2 i≠c.2 j)

theorem distinct {c : Config 17} {m v : Move 17} {i : ℤ}
    (h : separates c m i=true) (e : applyMove c v=applyMove c m) : v=m := by
  obtain ⟨w,d,t⟩ := m
  obtain ⟨w',d',t'⟩ := v
  have q : t'=t := congrArg Prod.fst e
  subst t'
  have side : d'=d := by
    by_contra ne
    have k := congrArg (fun x : Config 17 => x.2 i) e.symm
    have g := of_decide_eq_true h
    cases d <;> cases d'
    · contradiction
    · change i+1≠0 ∧ (applyMove c (w,false,t)).2 i≠c.2 (i+1) at g
      apply g.2
      refine k.trans ?_
      exact ite_eq_right g.1
    · change i+(-1)≠0 ∧ (applyMove c (w,true,t)).2 i≠c.2 (i+(-1)) at g
      apply g.2
      refine k.trans ?_
      exact ite_eq_right g.1
    · contradiction
  subst d'
  have bit : w'=w := by
    cases d with
    | false => exact congrArg (fun x : Config 17 => x.2 1) e
    | true => exact congrArg (fun x : Config 17 => x.2 (-1)) e
  rw [bit]

def check (s : Fin 17) (b : Bool) : Prop :=
  (sample s b).1<2958 ∧
    ((iterate board (vacant 0) (sample s b).1).bind (fun x =>
      (act board x.s x.here).map (fun m =>
        (x.s,x.here,separates (view x) m (sample s b).2))))=some (s,b,true)

theorem checked : ∀ s b, check s b := by unfold check;decide +kernel

theorem trace (s : Fin 17) (b : Bool) :
    (sample s b).1<2958 ∧ ∃ c m,
      run board (blank 0) (sample s b).1=some c ∧ c.1=s ∧ c.2 0=b ∧
      act board s b=some m ∧ separates c m (sample s b).2=true := by
  obtain ⟨ht,h⟩ := checked s b
  cases e : iterate board (vacant 0) (sample s b).1 with
  | none => rw [e] at h;contradiction
  | some x =>
    rw [e,Option.bind_some] at h
    obtain ⟨m,f,k⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hs,hb,g⟩ := Prod.mk.inj k |>.imp_right Prod.mk.inj
    rw [hs,hb] at f
    refine ⟨ht,view x,m,?_,hs,hb,f,g⟩
    rw [←view_vacant]
    exact iterate_sound e

theorem stepForm (M : Machine 17) (c : Config 17) :
    step M c=(act M c.1 (c.2 0)).map (applyMove c) := rfl

theorem unique (M : Machine 17)
    (matchPath : ∀ t, t≤2958 → run M (blank 0) t=run board (blank 0) t) : M=board := by
  have all : ∀ s b, act M s b=act board s b := by
    intro s b
    obtain ⟨ht,c,m,g,hs,hb,a,det⟩ := trace s b
    have e := matchPath ((sample s b).1+1) ht
    rw [run_add,run_add board,matchPath _ (by omega),g] at e
    change step M c=step board c at e
    rw [stepForm,stepForm,hs,hb,a,Option.map_some] at e
    obtain ⟨v,f,k⟩ := Option.map_eq_some_iff.mp e
    rw [f,a,distinct det k]
  funext s
  exact Prod.ext (all s false) (all s true)

/-- A witness for sharpness only. It stops at the first composite left
candidate, so this modified table does not perform the search. -/
def cut : Machine 17 := fun s =>
  if s=4 then ((board s).1,none) else board s

theorem cutAt : ∃ c, run cut (blank 0) 2957=some c ∧ step cut c=none := by
  have h : (iterate cut (vacant 0) 2957).map (fun x => (x.s,x.here)) =
      some (4,true) := by decide +kernel
  obtain ⟨x,hx,hs⟩ := Option.map_eq_some_iff.mp h
  obtain ⟨a,b⟩ := Prod.mk.inj hs
  refine ⟨view x,?_,?_⟩
  · rw [←view_vacant];exact iterate_sound hx
  · rw [stepForm]
    change (act cut x.s x.here).map _=none
    rw [a,b];rfl

theorem survives {t : ℕ} {c : Config 17} (g : run cut (blank 0) t=some c) :
    run board (blank 0) t=some c := by
  induction t generalizing c with
  | zero => exact g
  | succ t ih =>
    rw [run_add] at g ⊢
    cases e : run cut (blank 0) t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e,Option.bind_some] at g
      rw [ih e,Option.bind_some]
      change step cut z=some c at g
      change step board z=some c
      have hm : ∀ s b, act cut s b=none ∨ act cut s b=act board s b := by decide +kernel
      rw [stepForm] at g ⊢
      rcases hm z.1 (z.2 0) with a|a
      · rw [a] at g;contradiction
      · rw [a] at g;exact g

theorem sameBefore (t : ℕ) (ht : t≤2957) :
    run cut (blank 0) t=run board (blank 0) t := by
  obtain ⟨c,h,_⟩ := cutAt
  rw [show 2957=t+(2957-t) by omega,run_add] at h
  cases g : run cut (blank 0) t with
  | none => rw [g] at h;contradiction
  | some z => exact (survives g).symm

theorem exactThreshold (k : ℕ) :
    (∀ M : Machine 17, (∀ t, t≤k → run M (blank 0) t=run board (blank 0) t) →
        M=board) ↔ 2958≤k := by
  constructor
  · intro h
    by_contra! bad
    have e := h cut (fun t ht => sameBefore t (by omega))
    have a := congrArg (fun M : Machine 17 => act M 4 true) e
    exact (by decide : act cut 4 true ≠ act board 4 true) a
  · intro h M g
    exact unique M (fun t ht => g t (by omega))

end TM17.Ascent
#print axioms TM17.Ascent.checked
#print axioms TM17.Ascent.unique
#print axioms TM17.Ascent.exactThreshold
