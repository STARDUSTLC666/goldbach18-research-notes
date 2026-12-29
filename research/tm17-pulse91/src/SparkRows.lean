import SparkCore
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Spark
open Split (trialCost)

def evenCost (p : ℕ) := 3*p+18 + trialCost 1 (p+1) + (5+(p+4)) +
  (3*(p+4)+16) + (4+(p+5+1))
def oddCost (p : ℕ) := 3*p+18 + trialCost 1 (p+1) + (4+(p+3+1))

theorem evenStep (p : ℕ) (h : p%2=0) : Go table (evenCost p) (seed p) (seed (p+5)) := by
  obtain ⟨a,⟨_,le,maximal⟩,t⟩ :=
    QueueColor.bounded rules 1 (p+1) (p+4) (by omega) [false] []
  have eq : a=1 := by
    have dvd : 2 ∣ p+4 := Nat.dvd_of_mod_eq_zero (by omega)
    by_contra ne
    exact maximal 2 (by omega) (by omega) dvd
  subst a
  let x : Bits := [false,false]
  let y : Bits := [true,false,false]
  have out : Go table 5 (QueueColor.gate code labels (p+4) 1 [false] [])
      (L 15 (one (p+4) x) y) := rfl
  have rev := Go.sweepL (show act table 15 true = some (true,false,15) from rfl)
    (p+4) x y
  unfold y at rev
  rw [rep_push] at rev
  have toBlock : Go table (5+(p+4)) (QueueColor.gate code labels (p+4) 1 [false] [])
      (block (p+4)) := out.plus rev
  exact ((((openSeed p).plus t).plus toBlock).plus (openBlock (p+4))).plus (returnSeed (p+5))

theorem oddStep (p : ℕ) (h : p%2=1) : Go table (oddCost p) (seed p) (seed (p+3)) := by
  obtain ⟨a,⟨dvd,le,_⟩,t⟩ :=
    QueueColor.bounded rules 1 (p+1) (p+4) (by omega) [false] []
  have eq : a=0 := by
    by_contra ne
    rw [show a+1=2 by omega] at dvd
    have := Nat.mod_eq_zero_of_dvd dvd
    omega
  subst a
  exact ((openSeed p).plus t).plus (returnSeed (p+3))

def whenEven : ℕ → ℕ
  | 0 => 7
  | k+1 => whenEven k + evenCost (8*k) + oddCost (8*k+5)

def whenOdd (k : ℕ) := whenEven k + evenCost (8*k)

theorem generate (k : ℕ) :
    run table (blank 0) (whenEven k) = some (view (seed (8*k))) ∧
    run table (blank 0) (whenOdd k) = some (view (seed (8*k+5))) := by
  have e : run table (blank 0) (whenEven k) = some (view (seed (8*k))) := by
    induction k with
    | zero => exact fromBlank
    | succ k ih =>
      rw [whenEven,run_add,run_add,ih]
      simp only [Option.bind_some]
      rw [iterate_sound (evenStep (8*k) (by omega))]
      rw [show 8*(k+1)=8*k+5+3 by omega]
      exact iterate_sound (oddStep (8*k+5) (by omega))
  refine ⟨e,?_⟩
  rw [whenOdd,run_add,e]
  exact iterate_sound (evenStep (8*k) (by omega))

theorem seed21 : run table (blank 0) 2211 = some (view (seed 21)) := by
  have h := (generate 2).2
  rw [show whenOdd 2=2211 by decide +kernel] at h
  exact h

end TM17.Spark
#print axioms TM17.Spark.generate
#print axioms TM17.Spark.seed21
