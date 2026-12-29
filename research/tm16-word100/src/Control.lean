import Synchronize
/-! A statement solely in terms of the control labels of the raw run.
The match is dated at its final Q, not at the initial M. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

def tag (t : ℕ) : S := ((trace t).map Prod.fst).getD D

theorem traceTag {x : Frame} {t : ℕ} (h : trace t=some x) : tag t=x.1 := by
  rw [tag,h]
  rfl

theorem advanceTrace {x : Frame} {t : ℕ} (h : trace t=some x) (k : ℕ) :
    iter step x k=trace (t+k) := by
  unfold trace at h ⊢
  rw [iter_add,h]
  rfl

theorem atOffset {x : Frame} {t : ℕ} (h : trace t=some x) (k : ℕ) :
    (iter step x k).map Prod.fst=some (tag (t+k)) := by
  obtain ⟨y,e⟩ := always (t+k)
  rw [advanceTrace h,e,traceTag e]
  rfl

theorem pUnroll (t k : ℕ) (x : Frame) (h : trace t=some x) :
    runP k x ↔ (∀ i, i ≤ k → tag (t+i)=P) ∧ tag (t+k+1)=Q := by
  induction k generalizing x t with
  | zero =>
    obtain ⟨y,e⟩ := always (t+1)
    have one : step x=some y := (advanceTrace h 1).trans e
    simp [runP,seeHere,one,traceTag h,traceTag e]
  | succ k ih =>
    obtain ⟨y,e⟩ := always (t+1)
    have one : step x=some y := (advanceTrace h 1).trans e
    rw [runP,seeHere,one]
    simp only [Option.some.injEq,exists_eq_left',ih (t+1) y e]
    constructor
    · rintro ⟨b,f,endQ⟩
      refine ⟨?_,?_⟩
      · intro i lo
        cases i with
        | zero => exact (traceTag h).trans b
        | succ i =>
          rw [show t+(i+1)=t+1+i by omega]
          exact f _ (by omega)
      rw [show t+(k+1)+1=t+1+k+1 by omega]
      exact endQ
    · rintro ⟨f,endQ⟩
      refine ⟨(traceTag h).symm.trans (f 0 (by omega)),?_,?_⟩
      · intro i lo
        rw [show t+1+i=t+(i+1) by omega]
        exact f _ (by omega)
      rw [show t+1+k+1=t+(k+1)+1 by omega]
      exact endQ

/-- At start u take M O P, skip six labels, read precisely n P's and Q. -/
def pattern (u n : ℕ) : Prop :=
  tag u=M ∧ tag (u+1)=O ∧ tag (u+2)=P ∧
    (∀ i, i < n → tag (u+9+i)=P) ∧ tag (u+9+n)=Q

theorem matchesIff (u k : ℕ) (x : Frame) (a : trace u=some x) :
    pattern u (k+1) ↔ Word k x := by
  obtain ⟨y,h⟩ := always (u+9)
  rw [pattern,Word,atOffset a 1,atOffset a 2,advanceTrace a 9,h,traceTag a]
  simp only [Option.some.injEq,exists_eq_left',pUnroll (u+9) k y h,
    Nat.lt_succ_iff,Nat.add_succ]

def hit (t : ℕ) : Prop :=
  ∃ u n, 0<n ∧ n%2=0 ∧ pattern u n ∧ t=u+9+n
def firstHit (t : ℕ) : Prop := hit t ∧ ∀ j,j<t → ¬hit j

theorem parityHit {u n : ℕ} (pos : 0<n) (ev : n%2=0) (a : pattern u n) :
    phase_Event u := by
  obtain ⟨x,b⟩ := always u
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  exact ⟨x,b,k,by omega,(matchesIff u k x b).mp a⟩

theorem firstMatch {u : ℕ} (e : phase_First u) :
    ∃ n, Least n ∧ First (u+9+n) ∧ firstHit (u+9+n) ∧ pattern u n := by
  obtain ⟨n,h,f,_,_,words⟩ := pureFirst e
  have big := small h.1
  obtain ⟨m,eq⟩ := h.1.2.1
  obtain ⟨x,b,w⟩ := (words (n-1)).mpr (by omega)
  have a := (matchesIff _ _ _ b).mpr w
  rw [show n-1+1=n by omega] at a
  refine ⟨n,h,by rwa [show u+9+n=u+n+9 by omega],⟨⟨u,n,by omega,by omega,a,rfl⟩,?_⟩,a⟩
  rintro j le ⟨v,k,pos,ev,word,rfl⟩
  have past := parityHit pos ev word
  have low : u ≤ v := le_of_not_gt fun b => e.2 v b past
  have p := a.2.2.2.1 (v+9+k-(u+9)) (by omega)
  rw [show u+9+(v+9+k-(u+9))=v+9+k by omega,word.2.2.2.2] at p
  contradiction

theorem earlierHit {t : ℕ} (e : hit t) :
    ∃ j,j≤t ∧ firstHit j ∧ First j := by
  obtain ⟨v,k,pos,ev,w,rfl⟩ := e
  obtain ⟨u,le,g⟩ := phase_earlier (parityHit pos ev w)
  obtain ⟨n,_,a,b,m⟩ := firstMatch g
  refine ⟨_,?_,b,a⟩
  by_contra! lt
  have p := m.2.2.2.1 (v+9+k-(u+9)) (by omega)
  rw [show u+9+(v+9+k-(u+9))=v+9+k by omega,w.2.2.2.2] at p
  contradiction

theorem firstSame (t : ℕ) : firstHit t ↔ First t := by
  constructor
  · intro e
    obtain ⟨j,le,b,c⟩ := earlierHit e.1
    rw [show t=j from Nat.le_antisymm (le_of_not_gt fun r => e.2 _ r b.1) le]
    exact c
  · intro e
    obtain ⟨n,h,_,_⟩ := decode e
    obtain ⟨u,a,_,_⟩ := sync h
    obtain ⟨k,_,v,w,_⟩ := firstMatch a
    have eq : t=u+9+k := by
      exact Nat.le_antisymm (le_of_not_gt fun r => e.2 _ r v.1)
        (le_of_not_gt fun r => v.2 _ r e.1)
    rw [eq]
    exact w

theorem matchesGoal :
    ((∃ t, hit t) ↔ ∃ n, BadEven n) ∧
    (∀ t, hit t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  have ok (t : ℕ) (h : hit t) : ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    obtain ⟨j,le,_,b⟩ := earlierHit h
    obtain ⟨n,a,l⟩ := signalGoal.2 j b.1
    exact ⟨n,a,by omega⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · rintro ⟨t,s⟩
    obtain ⟨n,a,_⟩ := ok t s
    exact ⟨n,a⟩
  · intro b
    obtain ⟨t,a⟩ := signalGoal.1.mpr b
    obtain ⟨j,_,f⟩ := earlier a
    exact ⟨j,((firstSame j).mpr f).1⟩

end TM16.Bridge
#print axioms TM16.Bridge.matchesGoal
#print axioms TM16.Bridge.firstSame
#print axioms TM16.Bridge.firstMatch
