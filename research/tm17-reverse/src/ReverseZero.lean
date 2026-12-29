import ReverseSpec
/-! Renumber F to 0. The numerical time bound is a per-input
statement. Quantifying over inputs does not create a blank search. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 14000
namespace TM17.Reverse

def swap (s : Fin 17) : Fin 17 := if s=0 then 5 else if s=5 then 0 else s
def change (a : Move 17) : Move 17 := (a.1,a.2.1,swap a.2.2)
def lift (x : Config 17) : Config 17 := (swap x.1,x.2)
def normalized : Machine 17 := fun s =>
  ((table1 (swap s)).1.map change,(table1 (swap s)).2.map change)
def seed (n : ℕ) : Config 17 := (0,(four n).2)

theorem undo : ∀ s, swap (swap s)=s := by decide

theorem liftStep (x : Config 17) :
    step normalized (lift x)=(step table1 x).map lift := by
  unfold step normalized lift
  simp only [undo]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (table1 x.1).1 <;> rfl
  simp only [ite_true]
  cases (table1 x.1).2 <;> rfl

theorem liftRun (x : Config 17) (t : ℕ) :
    run normalized (lift x) t=(run table1 x t).map lift := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table1,ih]
    cases run table1 x t with
    | none => rfl
    | some y => exact liftStep y

theorem liftHalt (x : Config 17) (t : ℕ) :
    HaltAt normalized (lift x) t ↔ HaltAt table1 x t := by
  unfold HaltAt
  rw [liftRun]
  constructor
  · rintro ⟨y,h,e⟩
    obtain ⟨z,v,rfl⟩ := Option.map_eq_some_iff.mp h
    rw [liftStep,Option.map_eq_none_iff] at e
    exact ⟨z,v,e⟩
  rintro ⟨z,h,e⟩
  exact ⟨lift z,by rw [h];rfl,by rw [liftStep,e];rfl⟩

variable {n t : ℕ}

theorem exactClock (hn : 4≤n) :
    HaltAt normalized (seed n) t ↔ ¬Has n ∧ t=clock n :=
  (liftHalt (four n) t).trans (singleRow hn)

theorem criterion (hn : 4≤n) :
    (∃ t, HaltAt normalized (seed n) t) ↔ ¬Has n := by
  simp only [exactClock hn]
  exact ⟨fun ⟨_,h,_⟩ => h,fun h => ⟨_,h,rfl⟩⟩

theorem bounded (hn : 4≤n) (h : HaltAt normalized (seed n) t) : ¬Has n ∧ n≤2*t+4 := by
  obtain ⟨bad,rfl⟩ := (exactClock hn).mp h
  have u := clockBound hn
  exact ⟨bad,by omega⟩

theorem blankNever (t : ℕ) : ¬HaltAt normalized (TM17.blank 0) t :=
  fun h => blankLive t ((liftHalt (TM17.blank 5) t).mp h)

theorem eleven : ¬Has 11 := by
  rintro ⟨a,b,ha,hb,e⟩
  have h1 := ha.eq_two_or_odd
  have h2 := hb.eq_two_or_odd
  have bad : ¬Nat.Prime 9 := by decide
  rcases (show a=9 ∨ b=9 by omega) with rfl|rfl
  · exact bad ha
  exact bad hb

theorem sample (t : ℕ) : HaltAt normalized (seed 11) t ↔ t=2026 := by
  rw [exactClock (by decide),show clock 11=2026 by decide +kernel]
  exact ⟨fun h => h.2,fun e => ⟨eleven,e⟩⟩

end TM17.Reverse
#print axioms TM17.Reverse.exactClock
#print axioms TM17.Reverse.criterion
#print axioms TM17.Reverse.bounded
#print axioms TM17.Reverse.sample
#print axioms TM17.Reverse.blankNever
