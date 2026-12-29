import Slide6
import Mathlib.Data.Fintype.Card
/-! A sharp obstruction on the first twelve moves of the t=2,d=4 example. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace Slide6.Rank
open SixTape
abbrev Pair := Bool × Bool
def writes : List Pair :=
  [(true,true),(false,true),(true,true),(true,true),(true,true),(true,false),
    (false,false),(true,false),(true,false),(true,false),(false,false),(true,true)]

/-- Read bits are reconstructed from the writes on the fixed initial tape. -/
def rows (l r : Bits) : List Pair → List (Bool × Pair)
  | [] => []
  | (w,d)::rest =>
    let y := swing l r (w,d,())
    (front r,w,d)::rows y.back y.fore rest
def word := rows [true,false] [true,true,true,true,true,false,true] writes
def digit (i : ℕ) := word.getD i (false,false,false)
def emit (i : ℕ) := (digit i).2

variable {n : ℕ}
def Replays (m : Rules (Fin n)) (q : ℕ → Fin n) (k : ℕ) :=
  ∀ i : Fin k, m (q i.val) (digit i.val).1 =
    some ((emit i.val).1,(emit i.val).2,q (i.val+1))

def five : Rules (Fin 5)
  | 0,true => some (true,true,1)
  | 1,true => some (false,true,2)
  | 2,true => some (true,true,2)
  | 2,false => some (true,false,3)
  | 3,true => some (false,false,4)
  | 4,true => some (true,false,4)
  | 4,false => some (true,false,3)
  | _,_ => none

def q5 (i : ℕ) := ([0,1,2,2,2,2,3,4,4,4,3,4] : List (Fin 5)).getD i 0
def q6 (i : ℕ) := ([0,1,2,2,2,2,3,4,4,4,5,0,1] : List (Fin 6)).getD i 0
theorem near : Replays five q5 11 := by unfold Replays;decide +kernel
theorem full : Replays prog q6 12 := by unfold Replays;decide +kernel

def stamp (i : Fin 6) := [0,1,2,6,7,10].getD i.val (0 : ℕ)

theorem events : ∀ i : Fin 6, stamp i < 11 ∧ (digit (stamp i)).1=true ∧
    (digit (stamp i+1)).1=true := by decide +kernel
theorem distinct : ∀ i j : Fin 6,
    emit (stamp i)=emit (stamp j) → emit (stamp i+1)=emit (stamp j+1) → i=j := by
  decide +kernel

theorem lower (m : Rules (Fin n)) (q : ℕ → Fin n) (h : Replays m q 12) : 6 ≤ n := by
  have lock (i j : ℕ) (li : i<12) (lj : j<12)
      (a : (digit i).1=true) (b : (digit j).1=true) (eq : q i=q j) :
      emit i=emit j ∧ q (i+1)=q (j+1) := by
    have x := h ⟨i,li⟩
    have y := h ⟨j,lj⟩
    dsimp only at x y
    rw [a,eq] at x
    rw [b] at y
    have z := Option.some.inj (x.symm.trans y)
    simp only [Prod.mk.injEq] at z
    exact ⟨Prod.ext z.1 z.2.1,z.2.2⟩
  have inj : Function.Injective (fun i : Fin 6 => q (stamp i)) := by
    intro i j e
    obtain ⟨u,a,b⟩ := events i
    obtain ⟨v,c,d⟩ := events j
    obtain ⟨p,r⟩ := lock _ _ (by show stamp i<12;omega) (by show stamp j<12;omega) a c e
    have w := lock (stamp i+1) (stamp j+1) (by omega) (by omega) b d r
    exact distinct i j p w.1
  simpa using Fintype.card_le_of_injective _ inj
end Slide6.Rank
#print axioms Slide6.Rank.near
#print axioms Slide6.Rank.full
#print axioms Slide6.Rank.lower
