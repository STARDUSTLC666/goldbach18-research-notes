import NextWatch
/-! Nonterminal observations pin down both direction and write bit. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace TM17.Next.Touch

def Uneven (f : ℤ → Bool) :=
  ∃ i : ℤ, i+1≠0 ∧ i+(-1)≠0 ∧ f (i+1)≠f (i+(-1))

def witnessAt (z : Tape 17) (i : ℤ) : Bool :=
  decide (i+1≠0 ∧ i+(-1)≠0 ∧ (view z).2 (i+1)≠(view z).2 (i+(-1)))

def offsets : List ℤ := [2,-2,3,-3,4,5,-5,10]

def edgeCheck (j : Fin 17) (b : Bool) : Bool :=
  let w := witness j b
  match iterate machine (window w.1) w.2 with
  | none => false
  | some x =>
    match finiteStep machine x with
    | none => false
    | some y => decide (x.s=j ∧ x.here=b ∧ ¬flag (view x) ∧ ¬flag (view y)) &&
        offsets.any (witnessAt x)

theorem edges : ∀ j b, edgeCheck j b=true := by decide +kernel

theorem edgeAt (j : Fin 17) (b : Bool) :
    ∃ t x y, run machine initial t=some x ∧ step machine x=some y ∧
      x.1=j ∧ x.2 0=b ∧ ¬flag x ∧ ¬flag y ∧ Uneven x.2 := by
  obtain ⟨u,h⟩ := windows (c:=initial) ⟨_,boot⟩ (witness j b).1
  have ok := edges j b
  unfold edgeCheck at ok
  dsimp only at ok
  cases e : iterate machine (window (witness j b).1) (witness j b).2 with
  | none => rw [e] at ok; contradiction
  | some z =>
    rw [e] at ok
    dsimp only at ok
    cases r : finiteStep machine z with
    | none => rw [r] at ok; contradiction
    | some y =>
      rw [r] at ok
      obtain ⟨p,q⟩ := Bool.and_eq_true_iff.mp ok
      obtain ⟨a1,a2,a3,a4⟩ := of_decide_eq_true p
      obtain ⟨i,_,g⟩ := List.any_eq_true.mp q
      refine ⟨u+(witness j b).2,view z,view y,?_,?_,a1,a2,a3,a4,i,of_decide_eq_true g⟩
      · rw [run_add,h]
        exact iterate_sound e
      exact iterate_sound (show Go machine 1 z y from r)

theorem edgeAt0 (j : Fin 17) (b : Bool) :
    ∃ t x y, run machine0 initial0 t=some x ∧ step machine0 x=some y ∧
      x.1=j ∧ x.2 0=b ∧ ¬flag x ∧ ¬flag y ∧ Uneven x.2 := by
  obtain ⟨t,x,y,h,e,hj,hb,a,d,f⟩ := edgeAt (switch j) b
  refine ⟨t,lift x,lift y,?_,?_,?_,hb,fun r => a ((relabel x).mp r),
    fun r => d ((relabel y).mp r),f⟩
  · rw [show initial0=lift initial from rfl,liftRun,h]
    rfl
  · rw [liftStep,e]
    rfl
  change switch x.1=j
  rw [hj,twice]

variable {k : ℕ}

def paint (f : ℤ → Bool) (m : Move k) : Config k :=
  (m.2.2, fun i =>
    let j := i + (if m.2.1 then (1:ℤ) else -1)
    if j=0 then m.1 else f j)

theorem uniqueMove (f : ℤ → Bool) (h : Uneven f) :
    Function.Injective (paint (k:=k) f) := by
  obtain ⟨i,u,v,ne⟩ := h
  rintro ⟨w,d,s⟩ ⟨w',d',s'⟩ e
  have lab : s=s' := congrArg Prod.fst e
  have same := congrArg Prod.snd e
  have dir : d=d' := by
    have a := congrFun same i
    cases d <;> cases d' <;> try rfl
    · simp only [paint,Bool.false_eq_true,ite_false,ite_true,ite_eq_right v,ite_eq_right u] at a
      exact (ne a.symm).elim
    · simp only [paint,Bool.false_eq_true,ite_false,ite_true,ite_eq_right v,ite_eq_right u] at a
      exact (ne a).elim
  subst d'
  subst s'
  have bit : w=w' := by
    have a := congrFun same (-(if d then (1:ℤ) else -1))
    simpa only [paint,neg_add_cancel,ite_true] using a
  rw [bit]

def recode (f : Fin 17 → Fin k) (x : Config 17) : Config k := (f x.1,x.2)
def mapped (f : Fin 17 → Fin k) (m : Move 17) : Move k := (m.1,m.2.1,f m.2.2)

/-- The target may have different state names, even a noninjective
assignment. We ask for agreement only during normal search. -/
def Follows (m : Machine k) (f : Fin 17 → Fin k) : Prop :=
  ∀ t x, run machine0 initial0 t=some x → ¬flag x →
    run m (recode f initial0) t=some (recode f x)

theorem mustAgree {m : Machine k} {f : Fin 17 → Fin k} (h : Follows m f)
    (j : Fin 17) (b : Bool) :
    act m (f j) b=(act machine0 j b).map (mapped f) := by
  obtain ⟨t,x,y,a,e,hj,hb,u,v,asym⟩ := edgeAt0 j b
  subst j
  subst b
  have z : run machine0 initial0 (t+1)=some y := by rw [run_add,a];exact e
  have z' := h (t+1) y z v
  rw [run_add,h t x a u,Option.bind_some] at z'
  change (act m (f x.1) (x.2 0)).map (paint x.2)=some (recode f y) at z'
  change (act machine0 x.1 (x.2 0)).map (paint x.2)=some y at e
  obtain ⟨a0,ha,ea⟩ := Option.map_eq_some_iff.mp e
  obtain ⟨b0,hb,eb⟩ := Option.map_eq_some_iff.mp z'
  rw [ha,hb,Option.map_some]
  apply congrArg some
  apply uniqueMove _ asym
  rw [eb,←ea]
  rfl

end TM17.Next.Touch
#print axioms TM17.Next.Touch.edgeAt0
#print axioms TM17.Next.Touch.uniqueMove
#print axioms TM17.Next.Touch.mustAgree
