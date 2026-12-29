import States
/-! All sixteen initial states, and arbitrary deletions from the table.
The four complete starts and the short exceptional orbits are handled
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
  decide (t<166) && match iter (tick prog) (seed s) t with
  | none => false
  | some x => decide (x.state=i ∧ front x.fore=a)

def timeD : S → Bool → ℕ
  | D, false => 0
  | D, true => 114
  | A, false => 30
  | A, true => 29
  | B, false => 34
  | B, true => 164
  | E, false => 4
  | E, true => 117
  | F, false => 103
  | F, true => 104
  | G, false => 26
  | G, true => 85
  | H, false => 27
  | H, true => 107
  | I, false => 28
  | I, true => 100
  | J, false => 5
  | J, true => 8
  | K, false => 92
  | K, true => 31
  | L, false => 102
  | L, true => 101
  | M, false => 12
  | M, true => 25
  | N, false => 93
  | N, true => 94
  | O, false => 1
  | O, true => 33
  | P, false => 2
  | P, true => 9
  | Q, false => 3
  | Q, true => 11

theorem hitsD (i : S) (a : Bool) : reached D i a (timeD i a)=true := by
  cases i <;> cases a <;> rfl

def timeO : S → Bool → ℕ
  | D, false => 31
  | D, true => 113
  | A, false => 29
  | A, true => 28
  | B, false => 33
  | B, true => 163
  | E, false => 3
  | E, true => 116
  | F, false => 102
  | F, true => 103
  | G, false => 25
  | G, true => 84
  | H, false => 26
  | H, true => 106
  | I, false => 27
  | I, true => 99
  | J, false => 4
  | J, true => 7
  | K, false => 91
  | K, true => 30
  | L, false => 101
  | L, true => 100
  | M, false => 11
  | M, true => 24
  | N, false => 92
  | N, true => 93
  | O, false => 0
  | O, true => 32
  | P, false => 1
  | P, true => 8
  | Q, false => 2
  | Q, true => 10

theorem hitsO (i : S) (a : Bool) : reached O i a (timeO i a)=true := by
  cases i <;> cases a <;> rfl

def timeM : S → Bool → ℕ
  | D, false => 32
  | D, true => 114
  | A, false => 30
  | A, true => 29
  | B, false => 34
  | B, true => 164
  | E, false => 4
  | E, true => 117
  | F, false => 103
  | F, true => 104
  | G, false => 26
  | G, true => 85
  | H, false => 27
  | H, true => 107
  | I, false => 28
  | I, true => 100
  | J, false => 5
  | J, true => 8
  | K, false => 92
  | K, true => 31
  | L, false => 102
  | L, true => 101
  | M, false => 0
  | M, true => 25
  | N, false => 93
  | N, true => 94
  | O, false => 1
  | O, true => 33
  | P, false => 2
  | P, true => 9
  | Q, false => 3
  | Q, true => 11

theorem hitsM (i : S) (a : Bool) : reached M i a (timeM i a)=true := by
  cases i <;> cases a <;> rfl

def timeB : S → Bool → ℕ
  | D, false => 33
  | D, true => 115
  | A, false => 31
  | A, true => 30
  | B, false => 0
  | B, true => 165
  | E, false => 5
  | E, true => 118
  | F, false => 104
  | F, true => 105
  | G, false => 27
  | G, true => 86
  | H, false => 28
  | H, true => 108
  | I, false => 29
  | I, true => 101
  | J, false => 6
  | J, true => 9
  | K, false => 93
  | K, true => 32
  | L, false => 103
  | L, true => 102
  | M, false => 1
  | M, true => 26
  | N, false => 94
  | N, true => 95
  | O, false => 2
  | O, true => 34
  | P, false => 3
  | P, true => 10
  | Q, false => 4
  | Q, true => 12

theorem hitsB (i : S) (a : Bool) : reached B i a (timeB i a)=true := by
  cases i <;> cases a <;> rfl

theorem covered (s i : S) (a : Bool) (sel : s=D ∨ s=O ∨ s=M ∨ s=B) :
    ∃ t, t<166 ∧ ∃ x, iter step (startAt s) t=some x ∧ x.1=i ∧ x.2 0=a := by
  obtain ⟨t,h⟩ : ∃ t, reached s i a t=true := by
    rcases sel with rfl | rfl | rfl | rfl
    · exact ⟨_,hitsD _ _⟩
    · exact ⟨_,hitsO _ _⟩
    · exact ⟨_,hitsM _ _⟩
    · exact ⟨_,hitsB _ _⟩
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

theorem after7 (s : S) (d : s≠D) (o : s≠O) (m : s≠M) (b : s≠B) (p : s≠P) :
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
