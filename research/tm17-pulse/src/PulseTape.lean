import PulsePlan
/-!
Physical complemented alphabet. The left half-line is blank outside
the header. The right mask has one pulse on each prime-triggered skip.
0LM1RA_1RB1RK_---0LJ_0RQ1RE_0RO1RE_1RF1LM_1LH0LG_0LH0LI_0RB1RL_0RI1LJ_0RN1RD_0RL0RF_0RA1LG_1RN1RA_0LO1LP_1LC1LP_1LA1RL
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Beacon.Pulse
open Plan (marked WithOneTape)
def board : Machine 17
  | 0 => (some (false,false,12),some (true,true,0))
  | 1 => (some (true,true,1),some (true,true,10))
  | 2 => (none,some (false,false,9))
  | 3 => (some (false,true,16),some (true,true,4))
  | 4 => (some (false,true,14),some (true,true,4))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (true,false,7),some (false,false,6))
  | 7 => (some (false,false,7),some (false,false,8))
  | 8 => (some (false,true,1),some (true,true,11))
  | 9 => (some (false,true,8),some (true,false,9))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,11),some (false,true,5))
  | 12 => (some (false,true,0),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,0))
  | 14 => (some (false,false,14),some (true,false,15))
  | 15 => (some (true,false,2),some (true,false,15))
  | _ => (some (true,false,0),some (true,true,11))

def flip (x : Config 17) : Config 17 := (x.1,fun i => !(x.2 i))
def flipMove (a : Move 17) : Move 17 := (!a.1,a.2.1,a.2.2)
def initial (f : ℕ → Bool) := flip (start f)
def Stops (x : Config 17) (t : ℕ) :=
  ∃ y, run board x t=some y ∧ step board y=none

theorem actions : ∀ s b, act board s (!b) = (act machine0 s b).map flipMove :=
  by decide +kernel

theorem switch (x : Config 17) :
    step board (flip x)=(step machine0 x).map flip := by
  change (act board x.1 (!(x.2 0))).map (advanceView (flip x))=
    ((act machine0 x.1 (x.2 0)).map (advanceView x)).map flip
  rw [actions]
  cases act machine0 x.1 (x.2 0) with
  | none => rfl
  | some a =>
    change some _ = some _
    apply congrArg some
    apply Prod.ext
    · rfl
    funext i
    simp [advanceView,flipMove,flip]
    split <;> split <;> rfl

theorem simulate (x : Config 17) (t : ℕ) :
    run board (flip x) t=(run machine0 x t).map flip := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run board (flip x) t).bind _ =
      ((run machine0 x t).bind (step machine0)).map flip
    rw [ih]
    cases run machine0 x t with
    | none => rfl
    | some y => exact switch y

theorem stops_iff (x : Config 17) (t : ℕ) :
    Stops (flip x) t ↔ HaltAt0 x t := by
  unfold Stops HaltAt0
  rw [simulate]
  cases run machine0 x t with
  | none => simp
  | some y => simp [switch]

theorem specification :
    ((∃ t, Stops (initial marked) t) ↔ ∃ m, Bad m) ∧
    (∀ t, Stops (initial marked) t → ∃ m, Bad m ∧ m≤2*t+4) := by
  simp only [initial,stops_iff]
  exact exactSpec

theorem oneTape : WithOneTape (initial marked).2 := ⟨board,specification⟩

theorem header (f : ℕ → Bool) (i : ℤ) (hi : i≤6) :
    (initial f).2 i = true ↔ i= -4 ∨ i= -2 ∨ i= -1 ∨ 1≤i ∧ i≤4 := by
  change (!(input f).2 i)=true ↔ _
  rw [agree f 0 i (by omega)]
  cases i with
  | ofNat j =>
    change (j:ℤ)≤6 at hi
    have : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
    rcases this with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> first | exact iff_of_true rfl (by decide) | exact iff_of_false (by change false=true → False;decide) (by decide)
  | negSucc j =>
    change (!([false,false,true,false,true,true] : Bits)[j]?.getD true)=true ↔ _
    match j with
    | 0 | 1 | 2 | 3 | 4 | 5 => decide
    | j+6 =>
      rw [List.getElem?_eq_none (by simp)]
      exact iff_of_false (by decide) (by omega)


theorem blankPair : run board (blank 0) 2=some (blank 0) := by
  have h : Go board 2 (vacant 0) (R 0 [false] []) := rfl
  have e : view (R (k:=17) 0 [false] [])=blank 0 := by
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => exact allZero_cons allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_nil j
  rw [← view_vacant (k:=17) 0,iterate_sound h,e,view_vacant]

theorem blankNever (t : ℕ) : ¬ Stops (blank 0) t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    match t with
    | 0 =>
      rintro ⟨y,g,h⟩
      change some _=some _ at g
      cases g
      contradiction
    | 1 =>
      rintro ⟨y,g,h⟩
      change some _=some _ at g
      cases g
      contradiction
    | t+2 =>
      unfold Stops
      rw [Nat.add_comm,run_add,blankPair,Option.bind_some]
      exact ih _ (by omega)

end TM17.Beacon.Pulse
#print axioms TM17.Beacon.Pulse.oneTape
#print axioms TM17.Beacon.Pulse.header
#print axioms TM17.Beacon.Pulse.blankNever
