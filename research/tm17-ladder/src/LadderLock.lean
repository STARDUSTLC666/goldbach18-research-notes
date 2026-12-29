import LadderGrowth
/-!
The first 165 transitions determine the entire blank trace,
including all later transitions. Adapted from AscentUnique. The
selected observations are adapted from the coverage method of
CascadeCoverage. An extra cell per observation distinguishes the
two possible head movements even in the head-centred semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 40000000
set_option maxRecDepth 65536
namespace TM17.Ladder

def sample (s : Fin 17) (b : Bool) : ℕ × ℤ :=
  let t : (ℕ × ℤ) × (ℕ × ℤ) := match s with
  | 0 => ((0,1),(20,-3))
  | 1 => ((12,0),(31,0))
  | 2 => ((52,-2),(14,0))
  | 3 => ((65,-1),(4,0))
  | 4 => ((2,0),(39,-1))
  | 5 => ((111,-1),(50,-2))
  | 6 => ((36,0),(35,0))
  | 7 => ((58,0),(37,1))
  | 8 => ((38,0),(47,0))
  | 9 => ((9,0),(7,0))
  | 10 => ((41,-1),(3,-1))
  | 11 => ((49,0),(48,0))
  | 12 => ((13,0),(34,0))
  | 13 => ((164,-2),(42,-2))
  | 14 => ((0,0),(11,0))
  | 15 => ((1,0),(6,-2))
  | _ => ((101,1),(10,0))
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
  (sample s b).1<165 ∧
    ((iterate board (vacant 0) (sample s b).1).bind (fun x =>
      (act board x.s x.here).map (fun m =>
        (x.s,x.here,separates (view x) m (sample s b).2))))=some (s,b,true)

theorem checked : ∀ s b, act board s b≠none → check s b := by unfold check;decide +kernel

theorem trace (s : Fin 17) (b : Bool) (active : act board s b≠none) :
    (sample s b).1<165 ∧ ∃ c m,
      run board (blank 0) (sample s b).1=some c ∧ c.1=s ∧ c.2 0=b ∧
      act board s b=some m ∧ separates c m (sample s b).2=true := by
  obtain ⟨ht,h⟩ := checked s b active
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

def Extends (M : Machine 17) : Prop :=
  ∀ s b, act board s b≠none → act M s b=act board s b

theorem onlyHalt (s : Fin 17) (b : Bool) :
    act board s b=none ↔ s=14 ∧ b=false := by
  have h : ∀ s b, act board s b=none ↔ s=14 ∧ b=false := by decide +kernel
  exact h s b

theorem recovers (M : Machine 17)
    (matchPath : ∀ t, t≤165 → run M (blank 0) t=run board (blank 0) t) :
    Extends M := by
  intro s b active
  obtain ⟨ht,c,m,g,hs,hb,a,det⟩ := trace s b active
  have e := matchPath ((sample s b).1+1) ht
  rw [run_add,run_add board,matchPath _ (by omega),g] at e
  change step M c=step board c at e
  rw [stepForm,stepForm,hs,hb,a,Option.map_some] at e
  obtain ⟨v,f,k⟩ := Option.map_eq_some_iff.mp e
  rw [f,a,distinct det k]

theorem Extends.continues {M : Machine 17} {c : Config 17} (h : Extends M)
    (alive : ∀ t, run board c t≠none) (t : ℕ) : run M c t=run board c t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have next := alive (t+1)
    rw [run_add,run_add board,ih]
    rw [run_add] at next
    cases e : run board c t with
    | none => rfl
    | some d =>
      rw [e] at next
      change step board d≠none at next
      change step M d=step board d
      rw [stepForm,stepForm]
      rw [stepForm] at next
      rw [h d.1 (d.2 0) (fun bad => next (by rw [bad];rfl))]

theorem completeTrace (M : Machine 17) :
    (∀ t, t≤165 → run M (blank 0) t=run board (blank 0) t) ↔
    (∀ t, run M (blank 0) t=run board (blank 0) t) :=
  ⟨fun g => (recovers M g).continues blankAlive,fun g t _ => g t⟩

/-- Sharpness witness obtained by changing N0 into a halt. -/
def cut : Machine 17 := fun s =>
  if s=13 then (none,(board s).2) else board s

theorem cutAt : ∃ c, run cut (blank 0) 164=some c ∧ step cut c=none := by
  have h : (iterate cut (vacant 0) 164).map (fun x => (x.s,x.here)) =
      some (13,false) := by decide +kernel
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

theorem sameBefore (t : ℕ) (ht : t≤164) :
    run cut (blank 0) t=run board (blank 0) t := by
  obtain ⟨c,h,_⟩ := cutAt
  rw [show 164=t+(164-t) by omega,run_add] at h
  cases g : run cut (blank 0) t with
  | none => rw [g] at h;contradiction
  | some z => exact (survives g).symm

theorem exactThreshold (k : ℕ) :
    (∀ M : Machine 17, (∀ t, t≤k → run M (blank 0) t=run board (blank 0) t) →
        ∀ t, run M (blank 0) t=run board (blank 0) t) ↔ 165≤k := by
  constructor
  · intro h
    by_contra! bad
    have e := h cut (fun t ht => sameBefore t (by omega)) (164+1)
    obtain ⟨c,g,stop⟩ := cutAt
    apply blankAlive (164+1)
    rw [←e,run_add,g]
    exact stop
  · intro h M g
    exact (completeTrace M).mp (fun t ht => g t (by omega))

end TM17.Ladder
#print axioms TM17.Ladder.onlyHalt
#print axioms TM17.Ladder.recovers
#print axioms TM17.Ladder.Extends.continues
#print axioms TM17.Ladder.completeTrace
#print axioms TM17.Ladder.exactThreshold
