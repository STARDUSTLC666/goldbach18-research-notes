import States
/-! All sixteen initial states, and arbitrary deletions from the table.
The two complete starts and the short exceptional orbits are handled
separately. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
namespace TM16.Bridge
open ZeroStart S

def startAt (s : S) : Frame := (s,fun _ => false)

theorem atStart (s : S) : view (seed s)=startAt s := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i <;> rfl

theorem iterView (x : Zipper S) (t : ℕ) :
    iter step (view x) t=(iter (tick prog) x t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter step _ t).bind step=((iter _ x t).bind _).map view
    rw [ih]
    cases iter (tick prog) x t with
    | none => rfl
    | some z => exact stepView z

def reached (s i : S) (a : Bool) (t : ℕ) : Bool :=
  decide (t<285) && match iter (tick prog) (seed s) t with
  | none => false
  | some x => decide (x.state=i ∧ front x.fore=a)

def timeD : S → Bool → ℕ
  | D, false => 0
  | D, true => 284
  | A, false => 22
  | A, true => 21
  | B, false => 15
  | B, true => 67
  | E, false => 4
  | E, true => 53
  | F, false => 92
  | F, true => 32
  | G, false => 18
  | G, true => 17
  | H, false => 19
  | H, true => 38
  | I, false => 20
  | I, true => 29
  | J, false => 5
  | J, true => 8
  | K, false => 23
  | K, true => 44
  | L, false => 31
  | L, true => 30
  | M, false => 12
  | M, true => 16
  | N, false => 13
  | N, true => 14
  | O, false => 1
  | O, true => 250
  | P, false => 2
  | P, true => 9
  | Q, false => 3
  | Q, true => 11

theorem hitsD (i : S) (a : Bool) : reached D i a (timeD i a)=true := by
  cases i <;> cases a <;> rfl

def timeO : S → Bool → ℕ
  | D, false => 44
  | D, true => 283
  | A, false => 21
  | A, true => 20
  | B, false => 14
  | B, true => 66
  | E, false => 3
  | E, true => 52
  | F, false => 91
  | F, true => 31
  | G, false => 17
  | G, true => 16
  | H, false => 18
  | H, true => 37
  | I, false => 19
  | I, true => 28
  | J, false => 4
  | J, true => 7
  | K, false => 22
  | K, true => 43
  | L, false => 30
  | L, true => 29
  | M, false => 11
  | M, true => 15
  | N, false => 12
  | N, true => 13
  | O, false => 0
  | O, true => 249
  | P, false => 1
  | P, true => 8
  | Q, false => 2
  | Q, true => 10

theorem hitsO (i : S) (a : Bool) : reached O i a (timeO i a)=true := by
  cases i <;> cases a <;> rfl

theorem covered (s i : S) (a : Bool) (sel : s=D ∨ s=O) :
    ∃ t, t<285 ∧ ∃ x, iter step (startAt s) t=some x ∧ x.1=i ∧ x.2 0=a := by
  obtain ⟨t,h⟩ : ∃ t, reached s i a t=true := by
    rcases sel with rfl | rfl
    · exact ⟨_,hitsD _ _⟩
    · exact ⟨_,hitsO _ _⟩
  simp only [reached,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨lo,u⟩ := h
  cases e : iter (tick prog) (seed s) t with
  | none => rw [e] at u; contradiction
  | some x =>
    rw [e] at u
    have test : x.state=i ∧ front x.fore=a := of_decide_eq_true u
    refine ⟨t,lo,view x,?_,test.1,?_⟩
    · rw [←atStart,iterView,e];rfl
    · change x.fore.getD 0 false=a
      rw [←List.headD_eq_getD];exact test.2

def drifts (x : Zipper S) := (x.state=N ∨ x.state=F ∨ x.state=J) ∧ x.fore=[]

theorem after7 (s : S) (d : s≠D) (o : s≠O) (p : s≠P) :
    ∃ x, iter (tick prog) (seed s) 7=some x ∧ drifts x := by
  cases s <;> first | contradiction | refine ⟨_,rfl,?_⟩
  all_goals
    unfold drifts
    first | exact ⟨.inl rfl,rfl⟩ | exact ⟨.inr (.inl rfl),rfl⟩ | exact ⟨.inr (.inr rfl),rfl⟩

theorem drift {z : Zipper S} (a : drifts z) (k : ℕ) :
    ∃ x, iter (tick prog) z k = some x ∧ x.state=z.state ∧ x.fore=[] := by
  induction k with
  | zero => exact ⟨z,rfl,rfl,a.2⟩
  | succ k ih =>
    obtain ⟨⟨s,l,r⟩,e,v,w⟩ := ih
    change r=[] at w
    subst r
    change s=z.state at v
    have h := a.1
    rw [←v] at h
    change ∃ x,(iter (tick prog) z k).bind (tick prog)=some x ∧ _
    rw [e,Option.bind_some]
    rcases h with rfl|rfl|rfl <;> exact ⟨_,rfl,v,rfl⟩

theorem cycleP : iter step (startAt P) 7=some (startAt P) := by
  rw [←atStart,iterView]
  have e : iter (tick prog) (seed P) 7=some ⟨P,[false,false,false,false],[]⟩ := rfl
  rw [e]
  apply congrArg some
  refine Prod.ext rfl (funext fun j => ?_)
  cases j with
  | ofNat => rfl
  | negSucc i => exact SameBits.zeros 4 i

end TM16.Bridge
#print axioms TM16.Bridge.covered
#print axioms TM16.Bridge.cycleP
