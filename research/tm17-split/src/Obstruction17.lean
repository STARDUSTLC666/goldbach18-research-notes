import Finite17
import Stretch17
import KStart17
/-! Complete single-instruction exclusion. The interval between the two
requested signals is unbounded. O0 can be reused any number of times. -/
set_option autoImplicit false
namespace TM17.Split
open Orbit

theorem signalBarrier (o : Hole) :
    ∀ t, run (table o) (signal 7 5) t ≠ some (signal 11 3) := by
  change Safe o (signal 7 5)
  rcases o with _|⟨w,d,⟨s,hs⟩⟩
  · rw [←srcView]
    exact halted rfl (fun h => (by decide : (view src).2 (-6) ≠ target.2 (-6))
      (congrArg (fun c : Config 17 => c.2 (-6)) h))
  have hs0 : s=0 ∨ s=1 ∨ s=2 ∨ s=3 ∨ s=4 ∨ s=5 ∨ s=6 ∨ s=7 ∨ s=8 ∨ s=9 ∨ s=10 ∨ s=11 ∨ s=12 ∨ s=13 ∨ s=14 ∨ s=15 ∨ s=16 := by omega
  cases w <;> cases d <;> rcases hs0 with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact safe0LA
  · exact safe0LB
  · exact safe0LC
  · exact safe0LD
  · exact safe0LE
  · exact safe0LF
  · exact safe0LG
  · exact safe0LH
  · exact safe0LI
  · exact safe0LJ
  · exact safe0LK
  · exact safe0LL
  · exact safe0LM
  · exact safe0LN
  · exact safe0LO
  · exact safe0LP
  · exact safe0LQ
  · exact safe0RA
  · exact safe0RB
  · exact safe0RC
  · exact safe0RD
  · exact safe0RE
  · exact safe0RF
  · exact safe0RG
  · exact safe0RH
  · exact safe0RI
  · exact safe0RJ
  · exact safe0RK
  · exact safe0RL
  · exact safe0RM
  · exact safe0RN
  · exact safe0RO
  · exact safe0RP
  · exact safe0RQ
  · exact safe1LA
  · exact safe1LB
  · exact safe1LC
  · exact safe1LD
  · exact safe1LE
  · exact safe1LF
  · exact safe1LG
  · exact safe1LH
  · exact safe1LI
  · exact safe1LJ
  · exact safe1LK
  · exact safe1LL
  · exact safe1LM
  · exact safe1LN
  · exact safe1LO
  · exact safe1LP
  · exact safe1LQ
  · exact safe1RA
  · exact safe1RB
  · exact safe1RC
  · exact safe1RD
  · exact safe1RE
  · exact safe1RF
  · exact safe1RG
  · exact safe1RH
  · exact safe1RI
  · exact safe1RJ
  · exact safe1RK
  · exact safe1RL
  · exact safe1RM
  · exact safe1RN
  · exact safe1RO
  · exact safe1RP
  · exact safe1RQ

theorem earliestTwelve : Rows.First 7 5 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb e
  have := pb.two_le
  by_contra! small
  have bad : a=10 ∨ a=9 ∨ b=4 := by omega
  rcases bad with rfl|rfl|rfl
  · exact (by decide : ¬Nat.Prime 10) pa
  · exact (by decide : ¬Nat.Prime 9) pa
  · exact (by decide : ¬Nat.Prime 4) pb

theorem earliestFourteen : Rows.First 11 3 := by
  refine ⟨by decide,by decide,?_⟩
  intro a b pa pb eq
  have := pb.two_le
  by_contra! sm
  have e : a=12 := by omega
  exact (by decide : ¬Nat.Prime 12) (e ▸ pa)

theorem noFourteenEntry (o : Hole) {y : Config 17} (entry : Rows.Row pair' 14 y) :
    ¬reaches (table o) (signal 7 5) y := by
  intro h
  have a := Rows.arrival (scanRules o) entry earliestFourteen rfl
  obtain ⟨t,_,g⟩ := h.trans a
  exact signalBarrier o t g

theorem singleSlotObstruction (o : Hole) {base : ℕ} (bound : base≤12) :
    ¬Rows.Reset (table o) pair' signal base := by
  intro r
  obtain ⟨_,h,e⟩ := r 7 5 earliestTwelve bound (by decide)
  exact noFourteenEntry o e h

end TM17.Split
#print axioms TM17.Split.signalBarrier
#print axioms TM17.Split.noFourteenEntry
#print axioms TM17.Split.singleSlotObstruction
