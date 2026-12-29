import NextTouch
import NextSpec
/-! Local detection on the single-mark run. These predicates are external
observations. They do not alter the official one-cell transition function. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Next.Touch
variable {t u : ℕ} {z : Config 17}

theorem two (h : flag z) : run machine z 2=some z := by
  rcases z with ⟨s,f⟩
  rcases h with (⟨rfl,h,k⟩ | ⟨rfl,h,k⟩)
  · change f 0=false at h
    change f 1=false at k
    change (step machine (12,f)).bind (step machine)=_
    have fst : step machine (12,f)=some (1,fun i => f (i+1)) := by
      unfold step
      simp only [h,Bool.false_eq_true,ite_false]
      change some ((1:Fin 17),fun i => if i+1=0 then false else f (i+1))=_
      congr 2
      funext i
      split
      · rename_i e
        rw [e,h]
      rfl
    rw [fst,Option.bind_some]
    unfold step
    simp only [zero_add,k,Bool.false_eq_true,ite_false]
    change some ((12:Fin 17),fun i => if i+(-1)=0 then false else f (i+(-1)+1))=_
    congr 2
    funext i
    rw [show i+(-1)+1=i by omega]
    split
    · rename_i e
      rw [show i=1 by omega,k]
    rfl
  · change f 0=false at h
    change f (-1)=false at k
    change (step machine (1,f)).bind (step machine)=_
    have fst : step machine (1,f)=some (12,fun i => f (i+(-1))) := by
      unfold step
      simp only [h,Bool.false_eq_true,ite_false]
      change some ((12:Fin 17),fun i => if i+(-1)=0 then false else f (i+(-1)))=_
      congr 2
      funext i
      split
      · rename_i e
        rw [e,h]
      rfl
    rw [fst,Option.bind_some]
    unfold step
    simp only [zero_add,k,Bool.false_eq_true,ite_false]
    change some ((1:Fin 17),fun i => if i+1=0 then false else f (i+1+(-1)))=_
    congr 2
    funext i
    rw [show i+1+(-1)=i by omega]
    split
    · rename_i e
      rw [show i= -1 by omega,k]
    rfl

def SeenAt (t : ℕ) := ∃ z, run machine0 initial0 t=some z ∧ flag z
def RightAt (t : ℕ) := ∃ z, run machine0 initial0 t=some z ∧
  z.1=12 ∧ z.2 0=false ∧ z.2 1=false

theorem relabel (x : Config 17) : flag (lift x) ↔ flag x := by
  have a : ∀ j, switch j=12 ↔ j=12 := by decide
  have b : ∀ j, switch j=1 ↔ j=1 := by decide
  simp only [flag,lift,a,b]

theorem atCycle (hit : SeenAt t) : run machine0 initial0 t=run machine0 initial0 (t+2) := by
  obtain ⟨x,h,f⟩ := hit
  rw [show initial0=lift initial from rfl,liftRun] at h
  obtain ⟨z,r,rfl⟩ := Option.map_eq_some_iff.mp h
  rw [sameTime,run_add,r,Option.bind_some]
  exact (two ((relabel z).mp f)).symm

theorem exactSensor (t : ℕ) :
    SeenAt t ↔ ∃ u, t<u ∧ run machine0 initial0 t=run machine0 initial0 u := by
  refine ⟨fun h => ⟨t+2,by omega,atCycle h⟩,?_⟩
  rintro ⟨u,lt,eq⟩
  obtain ⟨⟨n,_,_,_,b,r⟩,_⟩ := exactStart lt eq
  refine ⟨_,r,(relabel _).mpr ?_⟩
  cases b
  · exact .inl ⟨rfl,rfl,rfl⟩
  exact .inr ⟨rfl,rfl,rfl⟩

theorem timedSensor (h : SeenAt t) :
    ∃ n, Bad n ∧ (∀ m, Bad m → n≤m) ∧ n≤t ∧
      ∃ b, run machine0 initial0 t=some (lift (phase n b)) := by
  exact (exactStart (by omega : t<t+2) (atCycle h)).1

theorem rightSound (hit : RightAt t) : SeenAt t := by
  obtain ⟨x,h,f⟩ := hit
  exact ⟨_,h,.inl f⟩

theorem rightComplete (h : ∃ n, Bad n) : ∃ t, RightAt t := by
  obtain ⟨a,u,r⟩ := (oneSeed solo).mpr h
  obtain ⟨i,_,_,_,t,g⟩ := timed (s:=solo) r
  change run machine initial t=some (view (endFrame (rowAt solo i) [])) at g
  refine ⟨t,lift (view (endFrame (rowAt solo i) [])),?_,rfl,rfl,rfl⟩
  rw [show initial0=lift initial from rfl,liftRun,g]
  rfl

theorem rightIff : (∃ t, RightAt t) ↔ ∃ n, Bad n := by
  refine ⟨?_,rightComplete⟩
  rintro ⟨t,h⟩
  obtain ⟨n,b,_⟩ := timedSensor (rightSound h)
  exact ⟨n,b⟩

theorem ordinary (j : Fin 17) (b : Bool) :
    ∃ t z, run machine0 initial0 t=some z ∧ z.1=j ∧ z.2 0=b ∧ ¬flag z := by
  obtain ⟨t,x,h,hj,hb,off⟩ := allPairs (c:=initial) ⟨_,boot⟩ (switch j) b
  refine ⟨t,lift x,?_,?_,hb,fun e => off ((relabel _).mp e)⟩
  · rw [show initial0=lift initial from rfl,liftRun,h]
    rfl
  change switch x.1=j
  rw [hj,twice]

theorem noOneCell (stop : Fin 17 → Bool → Prop)
    (safe : ∀ t z, run machine0 initial0 t=some z → stop z.1 (z.2 0) → SeenAt t) :
    ∀ j b, ¬stop j b := by
  intro j b yes
  obtain ⟨a,x,g,hj,hb,off⟩ := ordinary j b
  obtain ⟨z,h,f⟩ := safe a x g (by rwa [hj,hb])
  exact off ((Option.some.inj (h.symm.trans g)) ▸ f)

end TM17.Next.Touch
#print axioms TM17.Next.Touch.exactSensor
#print axioms TM17.Next.Touch.timedSensor
#print axioms TM17.Next.Touch.rightIff
#print axioms TM17.Next.Touch.noOneCell
