import TraceGoal
/-! Relate the 17-state lower bound to the public observation sequence
of skayla2007 with OpenAI Codex, following cyanseek's comment 20861599
in discussion #15484. The reference serves only as a source of actions. -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 16000
namespace TM17.Trace93
open Shortcut (haltAt)

def ref : Machine 18
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (true,false,1),some (false,true,2))
  | 3 => (some (true,true,14),some (true,false,14))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,17))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (true,false,16),some (true,true,12))
  | 15 => (some (false,false,9),some (true,false,15))
  | 16 => (some (false,false,15),some (true,false,16))
  | _ => (some (true,false,15),some (true,true,2))

theorem sourceWord : Matches ref 0 1025 := fromSegment (by decide +kernel)

/-- Both machines start in state 0 on blank tape. No state names are compared. -/
def Agrees (m : Machine 17) (d : ℕ) :=
  ∀ i, i<d → ink m 0 i=ink ref 0 i

theorem agreesIff {m : Machine 17} {d : ℕ} (h : d≤1025) :
    Agrees m d ↔ Matches m 0 d := by
  constructor
  · intro a i l
    exact (a i l).trans (sourceWord _ (by omega))
  · intro a i l
    exact (a _ l).trans (sourceWord _ (by omega)).symm

theorem cap (d : ℕ) :
    (∃ m : Machine 17, Agrees m d ∧ ∃ t, haltAt m (blank 0) t) ↔ d≤1024 := by
  constructor
  · rintro ⟨m,g,z⟩
    have a : Agrees m (min d 1025) := fun i h => g i (by omega)
    have e := (exactBlank _).mp ⟨m,(agreesIff (by omega)).mp a,z⟩
    omega
  · intro h
    obtain ⟨m,g,z⟩ := (exactBlank _).mpr h
    exact ⟨m,(agreesIff (by omega)).mpr g,z⟩

theorem allHaltTimes {m : Machine 17} {t : ℕ} (a : Agrees m 207)
    (f : haltAt m (blank 0) t) : t=1024 :=
  exactTime (beginsOf ((agreesIff (by decide)).mp a) le_rfl) f

theorem timedBarrier {m : Machine 17} (a : Agrees m 207)
    (g : Timing m 0) : ¬∃ t, haltAt m (blank 0) t :=
  noTimedHalt (beginsOf ((agreesIff (by decide)).mp a) le_rfl) g

theorem restrictedIff :
    (∃ m : Machine 17, Agrees m 207 ∧ Correct m 0) ↔
      ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  simp only [agreesIff (d:=207) (by decide)]
  exact conditionalEquivalence

end TM17.Trace93
#print axioms TM17.Trace93.cap
#print axioms TM17.Trace93.allHaltTimes
#print axioms TM17.Trace93.timedBarrier
#print axioms TM17.Trace93.restrictedIff
