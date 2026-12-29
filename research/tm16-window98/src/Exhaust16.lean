import Ports16
set_option autoImplicit false
set_option maxHeartbeats 8000000
namespace Ports16
open S
/-- Every instruction is prescribed except E0,J0,J1,Q1. -/
def base (v r : Bool) : Partial :=
  fun k => if k.1 = J then none else part v r false k

theorem j_works {v r : Bool} {m : Table} (h : Covers m (base v r))
    (accept : joint m) (b : Bool) : m (J,b) ≠ none := by
  intro fail
  apply noHaltAux m v r b _ accept
  intro k a t
  rcases k with ⟨s,u⟩
  by_cases hs : s = J
  · subst s
    simp [part] at t
    rcases t with ⟨rfl,rfl⟩
    exact fail
  · apply h
    simp only [base,hs,ite_false]
    cases s <;> first | contradiction | exact t

theorem all_defined {v r : Bool} {m : Table} (h : Covers m (base v r))
    (accept : joint m) (sweep : m (Q,true) ≠ none) :
    ∀ k, m k ≠ none := by
  have first : m (E,false) ≠ none := by
    obtain ⟨n,hn⟩ := accept false
    cases n with
    | zero => change start false = goal false at hn; exact (by decide : start false ≠ goal false) hn |>.elim
    | succ n =>
      obtain ⟨_,u,hu,_⟩ := hn
      intro e
      change move _ (m (E,false)) = _ at hu
      rw [e] at hu
      contradiction
  rintro ⟨s,b⟩
  have known {k : Key} {a : Bool × Bool × S} (hk : base v r k = some (some a)) :
      m k ≠ none := by rw [h _ _ hk]; simp
  cases s <;> cases b <;> first
    | exact first
    | exact sweep
    | exact j_works h accept _
    | apply known; rfl

/-- The two original short paths still work after deleting O. No halt is
needed for either. Giving Q1 the action 0LB restores the ordinary release. -/
def merged (v r : Bool) : Table
  | (E,false) => some (false,false,J)
  | (J,false) => some (false,true,J)
  | (J,true) => some (false,true,P)
  | (Q,true) => some (false,false,B)
  | k => (base v r k).join

theorem tight (v r : Bool) :
    Covers (merged v r) (base v r) ∧ joint (merged v r) ∧ merged v r (Q,true) ≠ none := by
  refine ⟨?_,?_,by decide +revert⟩
  · rintro ⟨s,b⟩ a e
    cases s <;> cases b <;> first
      | contradiction
      | exact (congrArg Option.join e)
  · intro b
    cases b
    · exact ⟨5,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl⟩
    · exact ⟨3,rfl,_,rfl,rfl,_,rfl,rfl,_,rfl,rfl⟩

end Ports16
#print axioms Ports16.all_defined
#print axioms Ports16.tight
