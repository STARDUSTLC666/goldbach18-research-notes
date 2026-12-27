import OuterBest
import Window1549
import Advance1453
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option exponentiation.threshold 26000
namespace Frontier
open OddCert
variable {n d : ℕ}

theorem survives1549 (ev : n%2=0) (lo : 4≤n) : Live 1549 n := by
  by_cases a : n ≤ 10000000002
  · exact live_mono (Horizon.live ev lo a) (by decide)
  by_cases b : n ≤ 12000000002
  · exact live_mono (Outer.live ev (by omega) b) (by decide)
  exact over1549 ev (by omega)

private lemma gap30 {a : ℕ} (r : Rough 1549 a) : Rough 1552 a := by
  refine ⟨r.1,fun p pr h => r.2 p pr ?_⟩
  by_contra! l
  have cuts : ∀ i : Fin 3, ¬(1550+i.val).Prime := by decide +kernel
  exact cuts ⟨p-1550,by omega⟩ (by dsimp; rwa [show 1550+(p-1550)=p by omega])

theorem survives1552 (ev : n%2=0) (lo : 4≤n) : Live 1552 n := by
  obtain ⟨p,q,e,x,y⟩ := survives1549 ev lo
  exact ⟨p,q,e,gap30 x,gap30 y⟩

theorem bound1553 (ev : n%2=0) (l : Last n d) : 1553≤d := by
  have x := above540 ev l
  exact Nat.lt_of_not_ge (fun e => l.2 (live_mono (survives1552 ev (by omega)) e))

theorem restrict1553 (ev : n%2=0) (l : Last n d) :
    540000018≤n ∧ (2207≤d ∨ 12000000004≤n) ∧
    (n≤10000000002 ∨ 5001≤d ∨ 12000000004≤n) := by
  obtain ⟨x,h⟩ := restrict1453 ev l
  by_cases y : n≤10000000002
  · omega
  by_cases u : n≤12000000002
  · have a : 5001≤d :=
      Nat.lt_of_not_ge (fun e => l.2 (live_mono (Outer.live ev (by omega) u) e))
    omega
  omega
end Frontier

namespace New18
open Frontier
variable {d : ℕ}

def interval1553 (d : ℕ) : List ℕ :=
  (interval79 d).filter (fun n => decide (540000018≤n ∧ (2207≤d ∨ 12000000004≤n) ∧
    (n≤10000000002 ∨ 5001≤d ∨ 12000000004≤n)))

def test1553 (d : ℕ) := (interval1553 d).all (fun n => !(stopBit d n))

theorem test1553_ok : test1553 d = true ↔ SafeDepth d := by
  simp only [test1553,interval1553,interval79,List.all_eq_true,List.mem_filter,List.mem_range,
    lt_min_iff,Bool.not_eq_true',← Bool.not_eq_true,decide_eq_true_eq,stopBit_ok]
  constructor
  · intro f n ev lo sq _ l
    exact f n ⟨⟨⟨upper6 ev l,upper68 ev l⟩,ev,lo,sq,upper79 ev l⟩,restrict1553 ev l⟩ l
  intro g n h z
  exact g n h.1.2.1 h.1.2.2.1 h.1.2.2.2.1 (cut h.1.2.1 z) z

theorem gb_test1553 : GB ↔ ∀ d, d.Prime → 1553≤d → test1553 d=true := by
  simp only [test1553_ok,←monitor_ok]
  rw [gb_iff_monitors]
  constructor
  · exact fun f d p u => f d p (by omega)
  intro f d p _
  by_cases u : 1553≤d
  · exact f d p u
  rw [monitor_ok]
  intro n ev _ _ _ l
  exact u (bound1553 ev l)

theorem full_test1553 :
    FullNoRepeat ↔ ∀ d, d.Prime → 1553≤d → test1553 d=true :=
  full_equivalence.trans gb_test1553
end New18
#print axioms Frontier.survives1552
#print axioms Frontier.bound1553
#print axioms Frontier.restrict1553
#print axioms New18.test1553_ok
#print axioms New18.gb_test1553
#print axioms New18.full_test1553
