import ReverseRow
/-! Halting-time specification for the input with four marks.
The branch for a represented n identifies the largest left prime. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace TM17.Reverse

def HaltAt (m : Machine 17) (x : Config 17) (t : ℕ) :=
  ∃ y, run m x t=some y ∧ step m y=none

variable {m : Machine 17} {x : Config 17} {n t u : ℕ}

theorem tooLate (h : HaltAt m x t) (hu : t<u) : run m x u=none := by
  obtain ⟨z,here,dead⟩ := h
  have a : run m x (t+1)=none := by rw [run_add,here];exact dead
  rw [show u=t+1+(u-(t+1)) by omega,run_add,a];rfl

theorem unique (h : HaltAt m x t) (g : HaltAt m x u) : t=u := by
  rcases lt_trichotomy t u with lt|eq|gt
  · obtain ⟨z,e,_⟩ := g
    rw [tooLate h lt] at e
    contradiction
  · exact eq
  obtain ⟨z,e,_⟩ := h
  rw [tooLate g gt] at e
  contradiction

def clock (n : ℕ) := 3*n+5+total 2 (n-3)

theorem exactEnd (hn : 4≤n) (bad : ¬Has n) :
    run table1 (four n) (clock n)=some (view (terminal (n-1) [] [])) := by
  have b := mt (sameSum hn).mp bad
  rw [show n-2=n-3+1 by omega] at b
  have h := noPair true (n-3) le_rfl b [] []
  rw [show n-3+1=n-2 by omega,show n-3+2=n-1 by omega] at h
  rw [clock,run_add,launch n hn]
  exact iterate_sound h

theorem output (hn : 4≤n) (yes : Has n) :
    ∃ a b t, a.Prime ∧ b.Prime ∧ a+b=n ∧
      (∀ p q : ℕ, p.Prime → q.Prime → p+q=n → p≤a) ∧ 4*n+5≤t ∧
      run table1 (four n) t=some (view (drift a b [] [])) := by
  have y := (sameSum hn).mpr yes
  rw [show n-2=n-3+1 by omega] at y
  obtain ⟨a,b,t,⟨ha,hb,e,_,mx⟩,lo,v⟩ := found true (n-3) le_rfl y [] []
  refine ⟨a,b,3*n+5+t,ha,hb,by omega,?_,by omega,?_⟩
  · intro p q hp hq eq
    have := hq.two_le
    exact mx p q hp hq (by omega) (by omega)
  rw [show n-3+1=n-2 by omega] at v
  rw [run_add,launch n hn]
  exact iterate_sound v

theorem live (hn : 4≤n) (yes : Has n) (t : ℕ) : ¬HaltAt table1 (four n) t := by
  obtain ⟨a,b,i,_,_,_,_,_,h⟩ := output hn yes
  intro dead
  have g := tooLate dead (u:=i+(t+1)) (by omega)
  rw [run_add,h,Option.bind_some] at g
  have f := iterate_sound (forever true (t+1) (drift a b [] []).left)
  change run table1 (view (drift a b [] [])) (t+1)=_ at f
  rw [f] at g
  contradiction

theorem singleRow (hn : 4≤n) :
    HaltAt table1 (four n) t ↔ ¬Has n ∧ t=clock n := by
  have endAt (bad : ¬Has n) : HaltAt table1 (four n) (clock n) :=
    ⟨_,exactEnd hn bad,stop true _ _ _⟩
  constructor
  · intro h
    have bad := fun yes => live hn yes t h
    exact ⟨bad,unique h (endAt bad)⟩
  rintro ⟨bad,rfl⟩
  exact endAt bad

theorem clockBound (hn : 4≤n) : 4*n+5≤clock n := by
  have := lower le_rfl (n-3)
  unfold clock
  omega

theorem blank (t : ℕ) :
    Go table1 t (vacant 5) (R 5 (one t []) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ih.plus (show Go table1 1 (R 5 (one t []) []) (R 5 (one (t+1) []) []) from rfl)

theorem blankLive (t : ℕ) : ¬HaltAt table1 (TM17.blank 5) t := by
  intro h
  have g := tooLate h (u:=t+1) (by omega)
  rw [←view_vacant,iterate_sound (blank _)] at g
  contradiction

end TM17.Reverse
#print axioms TM17.Reverse.output
#print axioms TM17.Reverse.singleRow
#print axioms TM17.Reverse.clockBound
#print axioms TM17.Reverse.blankLive
