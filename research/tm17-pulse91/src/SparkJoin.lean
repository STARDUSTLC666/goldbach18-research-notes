import SparkRows
import RelayPair
/-! Separate tables. The handover occurs with the head at the zero just
before the first run. No resetting of the head or the tape is required. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Spark

def ready (p : ℕ) :=
  L (k:=17) 15 [false,false] (one (p+1) [false,true,true,false,false])

theorem seedView (p : ℕ) : view (seed p) = view (ready p) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one (p+1) [false,true,true])[j]?.getD false =
        (one (p+1) [false,true,true,false,false])[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      rw [read_rep,read_rep]
      have same (k : ℕ) :
          ([false,true,true] : Bits)[k]?.getD false =
            ([false,true,true,false,false] : Bits)[k]?.getD false := by
        match k with
        | 0 | 1 | 2 | 3 | 4 | _+5 => rfl
      rw [same]

theorem backToSeed (p : ℕ) :
    run Relay.table (view (Relay.pair p 1 [] [])) (p+1) = some (view (seed p)) := by
  have path : Go Relay.table (p+1) (Relay.pair p 1 [] []) (ready p) :=
    Go.sweepL (show act Relay.table 15 true = some (true,false,15) from rfl)
      (p+1) [false,false] [false,true,true,false,false]
  rw [seedView]
  exact iterate_sound path

def wait (p : ℕ) : ℕ := Relay.leftTime p - (p+1)

theorem resume {p : ℕ} (hp : 2≤p) (bad : ¬p.Prime) :
    run Relay.table (view (seed p)) (wait p) = some (view (Relay.pair (p-2) 3 [] [])) := by
  have path : Go Relay.table (Relay.leftTime p) (Relay.pair p 1 [] [])
      (Relay.pair (p-2) 3 [] []) := Relay.badLeft hp bad 1 [] [false]
  have e := iterate_sound path
  have t : Relay.leftTime p = p+1+wait p := by
    unfold wait Relay.leftTime Relay.leftCost Relay.startCost
    omega
  rw [t,run_add,backToSeed] at e
  exact e

theorem connect (j : ℕ) :
    (run table (blank 0) (whenOdd (3*j+2))).bind
      (fun s => run Relay.table s (wait (24*j+21))) =
        some (view (Relay.pair (24*j+19) 3 [] [])) := by
  have bad : ¬(24*j+21).Prime := by
    intro pr
    have d : 3 ∣ 24*j+21 := ⟨8*j+7, by omega⟩
    have := (Nat.dvd_prime pr).mp d
    omega
  rw [(generate _).2,show 8*(3*j+2)+5=24*j+21 by omega]
  exact resume (by omega) bad

theorem connect22 :
    (run table (blank 0) 2211).bind
      (fun s => run Relay.table s (wait 21)) =
        some (view (Relay.pair 19 3 [] [])) := by
  rw [seed21]
  exact resume (by decide) (by decide)

end TM17.Spark
#print axioms TM17.Spark.resume
#print axioms TM17.Spark.connect
#print axioms TM17.Spark.connect22
