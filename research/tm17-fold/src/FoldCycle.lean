import FoldCells
/-! A complete classification of repetitions, including the readout and time. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Fold
open Rows (Bad)

def Signal (x : Config 17) : Prop := x.1=1 ∧ x.2 0=false ∧ x.2 (-1)=true

def mirror (x : Config 17) : Config 17 := (12,fun i => x.2 (i-1))

theorem swapSteps {x : Config 17} (a : Signal x) :
    step program x=some (mirror x) ∧ step program (mirror x)=some x := by
  obtain ⟨s,f⟩ := x
  obtain ⟨rfl,h,g⟩ := a
  change f 0=false at h
  change f (-1)=true at g
  constructor
  · unfold step
    dsimp only
    simp only [h,Bool.false_eq_true,ite_false]
    change some ((12:Fin 17),fun i : ℤ => if i+(-1)=0 then false else f (i+(-1)))=_
    apply congrArg some
    refine Prod.ext rfl ?_
    funext i
    change (if i+(-1)=0 then false else f (i+(-1)))=f (i-1)
    rw [Int.sub_eq_add_neg]
    split <;> simp_all
  · have head : (mirror (1,f)).2 0=true := g
    unfold step
    rw [head]
    change some ((1:Fin 17),fun i : ℤ => if i+1=0 then true else f (i+1-1))=_
    apply congrArg some
    refine Prod.ext rfl ?_
    funext i
    change (if i+1=0 then true else f (i+1-1))=f i
    rw [show i+1-1=i by omega]
    split
    · rw [show i= -1 by omega,g]
    · rfl

theorem signalPair (q : ℕ) : Signal (pair 1 q) := ⟨rfl,rfl,rfl⟩

theorem once {t : ℕ} {x y : Config 17} (h : trace t=some x) (a : step program x=some y) :
    trace (t+1)=some y := by
  change (trace t).bind (step program)=_
  rw [h,Option.bind_some,a]

theorem doubled {t : ℕ} {x : Config 17} (h : trace t=some x) (a : Signal x) :
    trace t=trace (t+2) := by
  rw [h,once (once h (swapSteps a).1) (swapSteps a).2]

theorem tail {s n : ℕ} (h : trace s=some (pair 1 (n-1))) (t : ℕ) (lo : s≤t) :
    trace t=some (pair 1 (n-1)) ∨ trace t=some (mirror (pair 1 (n-1))) := by
  induction t,lo using Nat.le_induction with
  | base => exact .inl h
  | succ t _ ih =>
    rcases ih with a|a
    · exact .inr (once a (swapSteps (signalPair _)).1)
    · exact .inl (once a (swapSteps (signalPair _)).2)

theorem now {i j : ℕ} (lt : i<j) (eq : trace i=trace j) :
    ∃ n, Least n ∧ (trace i=some (pair 1 (n-1)) ∨ trace i=some (mirror (pair 1 (n-1)))) := by
  obtain ⟨n,h⟩ := repeatForcesFailure lt eq
  obtain ⟨s,g⟩ := report h
  have a : trace i=trace (i+s*(j-i)) := periodic (M:=program) (x:=start) lt eq i le_rfl s
  have b := Nat.mul_le_mul_left s (show 1≤j-i by omega)
  refine ⟨n,h,?_⟩
  rw [a]
  exact tail g _ (by omega)

theorem rightEnd (n : ℕ) (lo : 6≤n) : (pair 1 (n-1)).2 ((n:ℤ)-1)=true := by
  rw [show (n:ℤ)-1=((n-2+1:ℕ):ℤ) by omega]
  exact (rightOfPair 1 (n-1) (n-2)).trans (decide_eq_true (by omega))

theorem timed {i j : ℕ} (lt : i<j) (eq : trace i=trace j) :
    ∃ n, Least n ∧ n≤i+1 := by
  obtain ⟨n,h,d⟩ := now lt eq
  have endCell := rightEnd n (atLeastSix h.1)
  refine ⟨n,h,?_⟩
  rcases d with a|a
  · have := radius (s:=0) (M:=program) a _ endCell
    omega
  · have := radius (s:=0) (M:=program) a n endCell
    omega

theorem exactSignal {t : ℕ} {x : Config 17} (h : trace t=some x) :
    Signal x ↔ ∃ n, Least n ∧ x=pair 1 (n-1) := by
  constructor
  · intro b
    obtain ⟨n,a,g|g⟩ := now (by omega) (doubled h b)
    · exact ⟨n,a,Option.some.inj (h.symm.trans g)⟩
    · have e := Option.some.inj (h.symm.trans g)
      have wrong : (12 : Fin 17)=1 := (congrArg Prod.fst e).symm.trans b.1
      contradiction
  · rintro ⟨n,_,rfl⟩
    exact signalPair _

theorem readsLeast (q : ℕ) : (∃ t, trace t=some (pair 1 q)) ↔ Least (q+1) := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,b,e⟩ := (exactSignal h).mp (signalPair q)
    have := pairInject e
    have := atLeastSix b.1
    rwa [show q+1=n by omega]
  · exact report


theorem classify (i j : ℕ) (lt : i<j) : trace i=trace j ↔
    (j-i)%2=0 ∧ ∃ n, Least n ∧
      (trace i=some (pair 1 (n-1)) ∨ trace i=some (mirror (pair 1 (n-1)))) := by
  have same (n : ℕ) (h : trace i=some (pair 1 (n-1)) ∨ trace i=some (mirror (pair 1 (n-1)))) :
      trace i=trace (i+2) ∧ trace i≠trace (i+1) := by
    have e := swapSteps (signalPair (n-1))
    rcases h with a|a
    · have b := once a e.1
      refine ⟨doubled a (signalPair _),?_⟩
      rw [a,b]
      intro g
      have : (1:Fin 17)=12 := congrArg Prod.fst (Option.some.inj g)
      contradiction
    · have b := once a e.2
      rw [a,b,once b e.1]
      refine ⟨rfl,?_⟩
      intro g
      have : (12:Fin 17)=1 := congrArg Prod.fst (Option.some.inj g)
      contradiction
  have back (a : trace i=trace (i+2)) (t : ℕ) (le : i≤t) :
      trace t=trace (t+(j-i)/2*2) := by
    have e := periodic (M:=program) (x:=start) (show i<i+2 by omega) a t le ((j-i)/2)
    rwa [show i+2-i=2 by omega] at e
  constructor
  · intro h
    obtain ⟨n,l,g⟩ := now lt h
    refine ⟨?_,n,l,g⟩
    by_contra! odd
    obtain ⟨a,b⟩ := same n g
    have c := back a (i+1) (by omega)
    rw [show i+1+(j-i)/2*2=j by omega] at c
    exact b (h.trans c.symm)
  rintro ⟨even,n,_,g⟩
  have e := back (same n g).1 i le_rfl
  rwa [show i+(j-i)/2*2=j by omega] at e

end TM17.Fold
#print axioms TM17.Fold.timed
#print axioms TM17.Fold.readsLeast
#print axioms TM17.Fold.classify

