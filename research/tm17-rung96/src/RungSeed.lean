import RungRoute
/-! Three separated marks generate the first representation in the
case n-3 is prime. In the shortened right block N erases the last mark. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 6000
namespace TM17.Rung
open Split (mark testTime)
variable {n p : ℕ}

def suffix (r : Bits) : Bits := true::false::true::false::false::r
def seedTape (p : ℕ) (r : Bits) :=
  R (k:=17) 0 [false,false] (zero p (true::false::suffix r))
def seed (n : ℕ) : Config 17 :=
  (0, fun i => decide (i=(n:ℤ)-2 ∨ i=n ∨ i=(n:ℤ)+2))

theorem viewSeed (hn : 6≤n) :
    view (seedTape (n-2) [false,false])=seed n := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [seed,decide_eq_true_eq]
  rw [show n-2=n-3+1 by omega]
  cases i with
  | negSucc j =>
    change (zero 2 [])[j]?.getD false=true ↔ _
    simp [read_rep]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep false (n-3) (one 1 (zero 1 (one 1 (zero 1
        (one 1 (zero 4 [])))))))[j]?.getD false=true ↔ _
      simp [read_rep]
      omega

theorem seedTrial (hp : 2≤p) (r : Bits) :
    Go table (p+1) (seedTape p r) (trial p [false] (suffix r)) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := [true,true,false,false]
  let y := true::false::suffix r
  have a : Go table 2 (seedTape (k+2) r) (R 13 x (zero k y)) := rfl
  have b := Go.sweepR (show act table 13 false=some (false,true,13) from rfl) k x y
  have c : Go table 1 (R 13 (zero k x) y) (trial (k+2) [false] (suffix r)) := rfl
  exact ((a.plus b).plus c).time (by omega)

theorem sparseRight (hp : p.Prime) (r : Bits) :
    Go table (bothCost p 3+1) (march p [false] (true::suffix r)) (front p 3 [false] r) := by
  have h := left hp.two_le [false] (true::suffix r)
  rw [(test hp.two_le [] []).1.zero.mpr hp] at h
  have a : Go table 5 (gate p 0 [false] (true::suffix r))
      (trial 3 (back p [false]) (false::r)) := rfl
  have g := (test (n:=3) (by omega) (back p [false]) (false::r))
  have b := g.2
  rw [g.1.zero.mpr (by decide)] at b
  have c : Go table 1 (gate 3 0 (back p [false]) (false::r)) (front p 3 [false] r) := rfl
  exact ((h.plus a).plus b).plus c

def startTime (p : ℕ) := p+1+testTime p+(mark p+2)+2+(bothCost (p-1) 3+1)+turnTime 3
theorem generate (hp : 4≤p) (bad : ¬p.Prime) (pr : (p-1).Prime) :
    Go table (startTime p) (seedTape p [false,false]) (pair (p-2) 6 [false] []) := by
  let r := [false,false]
  have a := (seedTrial (by omega : 2≤p) r).plus (test (by omega : 2≤p) [false] (suffix r)).2
  obtain ⟨u,v⟩ := positive (by omega) bad
  have b := inside u v [false] [false,true,false,false,false,false]
  have c := cross (by omega : 2≤p) [false] (suffix r)
  have g := (((a.plus b).plus c).plus (sparseRight pr r)).plus
    (turn pr.two_le (by decide : 3%2=1) [false] [])
  exact g

theorem launchThree (hn : 6≤n) (ev : 2∣n) (pr : (n-3).Prime) :
    run table (seed n) (startTime (n-2))=some (candidate (n+2) (n-4)) := by
  have b : ¬(n-2).Prime := by intro h;have := h.eq_two_or_odd;omega
  have g := generate (by omega) b (by rwa [show n-2-1=n-3 by omega])
  rw [←viewSeed hn,candidate,show n+2-(n-4)=6 by omega]
  exact iterate_sound g

theorem seedLift (hn : 6≤n) (ev : 2∣n) (pr : (n-3).Prime) :
    reaches table (seed n) (candidate (n+2) (n-4)) :=
  ⟨_,by unfold startTime;omega,launchThree hn ev pr⟩

end TM17.Rung
#print axioms TM17.Rung.launchThree
#print axioms TM17.Rung.seedLift
