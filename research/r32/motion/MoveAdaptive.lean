import MoveResidue
/-! Optimal alphabet for a static two-update alarm. A separate obstruction
allows unequal adaptive gaps for direction-only observations. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 3400000
namespace New18.Motion

theorem adaptive (i : Bool → ℕ) (j : Bool → Bool → ℕ)
    (pos : ∀ a, 0<i a) (pos2 : ∀ a b, 0<j a b)
    (span : ∀ a b, i a+j a b≤180000002)
    (f : Bool → Bool → Bool → Prop)
    (ok : ∀ t, let a := move t; let b := move (t+i a)
               f a b (move (t+i a+j a b)) → alarm t) :
    ∀ a b c, ¬f a b c := by
  intro a b c h
  obtain ⟨t,off,x,y,z⟩ := huge_triples (pos a) (pos2 a b) (span a b) a b c
  have q := ok t
  dsimp only at q
  rw [x,y,z] at q
  exact off (q h)

abbrev Output := Bool × Bool × Bool
def mark (a : Bool) : Output := (a,a,a)
def emit (x : FullConf) : Output := (x.2 0,(code x).1,dir x)

/-- A three-letter sensor leaves +++ and --- distinct and merges all others. -/
theorem ternary (x : FullConf) : swings x ↔
    ∃ a : Bool, emit x=mark a ∧ emit (fullStep x)=mark (!a) := by
  constructor
  · intro z
    rcases classify x z with ⟨s,h,b⟩|⟨s,h,b⟩
    · refine ⟨true,?_⟩
      unfold emit mark dir code
      change ((x.2 0,_,_) = _ ∧ ((fullStep x).2 0,
        (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).1,
        (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).2.1) = _)
      rw [s,h,b]
      exact ⟨rfl,rfl⟩
    refine ⟨false,?_⟩
    unfold emit mark dir code
    change ((x.2 0,_,_) = _ ∧ ((fullStep x).2 0,
      (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).1,
      (action (action x.1 (x.2 0)).2.2 ((fullStep x).2 0)).2.1) = _)
    rw [s,h,b]
    exact ⟨rfl,rfl⟩
  rintro ⟨a,h,g⟩
  simp only [mark,emit,Prod.mk.injEq] at h g
  rw [two_updates]
  cases a
  · exact .inl ⟨h.1,h.2.2,g.1,g.2.2⟩
  exact .inr ⟨h.2.1,h.2.2,g.2.1,g.2.2⟩

def observed (t : ℕ) : Output :=
  let x := run step blank t
  let u := action x.s x.h
  (x.h,u.1,u.2.1)
lemma observed_ok (t : ℕ) : observed t=emit (run fullStep fullBlank t) := by
  rw [full_run]
  rfl

def between (a : Bool) : Output := (true,false,a)
def stay (a : Bool) := if a then 10 else 72
def leave (a : Bool) := if a then 27 else 5
def enter (a : Bool) := if a then 28 else 86

lemma paths : ∀ a : Bool,
    (observed (stay a)=mark a ∧ observed (stay a+1)=mark a) ∧
    (observed (leave a)=mark a ∧ observed (leave a+1)=between a) ∧
    (observed (enter a)=between a ∧ observed (enter a+1)=mark (!a)) := by
  decide +kernel

/-- Even a bit chosen from all three fields must give a false hit
for each of the two possible phases within 87 updates. -/
theorem no_bit (a : Bool) (f : Output → Bool) :
    ∃ t, t≤86 ∧ ¬alarm t ∧ f (observed t)=f (mark a) ∧
      f (observed (t+1))=f (mark (!a)) := by
  obtain ⟨⟨u,v⟩,⟨w,x⟩,⟨y,z⟩⟩ := paths a
  by_cases s : f (mark a) = f (mark (!a))
  · exact ⟨stay a,by cases a <;> decide, initial (by cases a <;> decide),
      congrArg f u,(congrArg f v).trans s⟩
  by_cases b : f (between a)=f (mark a)
  · exact ⟨enter a,by cases a <;> decide,initial (by cases a <;> decide),
      (congrArg f y).trans b,congrArg f z⟩
  have h : f (between a)=f (mark (!a)) := by
    cases j : f (mark a) <;> cases k : f (mark (!a)) <;>
      cases l : f (between a) <;> simp [j,k,l] at s b ⊢
  exact ⟨leave a,by cases a <;> decide,initial (by cases a <;> decide),
    congrArg f w,(congrArg f x).trans h⟩
end New18.Motion
#print axioms New18.Motion.adaptive
#print axioms New18.Motion.ternary
#print axioms New18.Motion.no_bit
