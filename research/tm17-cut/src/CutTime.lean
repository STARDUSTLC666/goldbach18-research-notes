import CutRow
import Mathlib.Data.Nat.Find
/-! Count rows from an arbitrary verified finite prefix. A halt
identifies the least failed row without assuming a tape output format. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Cut

def bad (n : ℕ) := 4≤n ∧ 2∣n ∧ ¬hasPair n
def firstBad (n : ℕ) := bad n ∧ ∀ j<n, ¬bad j

variable {k : ℕ} {m : Machine k} {C : Layout k} {s : Fin k} {lo : ℕ}

structure Start (m : Machine k) (C : Layout k) (s : Fin k) (lo : ℕ) : Prop where
  size : 6≤lo
  even : 2∣lo
  earlier : ∀ j<lo, ¬bad j
  boot : ∃ t x, lo≤2*t+4 ∧ run m (blank s) t=some x ∧ ready C lo x

def halt (m : Machine k) (s : Fin k) (t : ℕ) :=
  ∃ z, run m (blank s) t=some z ∧ step m z=none

variable (L : Local m C) (A : Start m C s lo)
include L A

theorem reach (i : ℕ) (previous : ∀ j<i, hasPair (lo+2*j)) :
    ∃ t x, lo+2*i≤2*t+4 ∧ run m (blank s) t=some x ∧ ready C (lo+2*i) x := by
  induction i with
  | zero =>
    simp only [Nat.mul_zero,Nat.add_zero]
    exact A.boot
  | succ i ih =>
    obtain ⟨t,x,le,r,e⟩ := ih (fun j h => previous j (by omega))
    have lower := A.size
    have even := A.even
    obtain ⟨d,y,pos,g,b⟩ := (finish L (by omega) (by omega) e).1 (previous i (by omega))
    refine ⟨t+d,y,by omega,by rw [run_add,r,Option.bind_some,g],?_⟩
    rw [show lo+2*(i+1)=lo+2*i+2 by omega]
    exact b

omit L A in
theorem stopTime {i t : ℕ} {x : Config k}
    (g : run m (blank s) i=some x) (h : halt m s t) : i≤t := by
  by_contra! lt
  obtain ⟨z,u,w⟩ := h
  have a : run m (blank s) (t+1)=none := by
    change (run m (blank s) t).bind _ = _
    rw [u,Option.bind_some,w]
  rw [show i=t+1+(i-(t+1)) by omega,run_add,a] at g
  contradiction

theorem bound {t : ℕ} (h : halt m s t) : ∃ n, bad n ∧ n≤2*t+4 := by
  by_contra missing
  have lower := A.size
  have even := A.even
  obtain ⟨j,x,le,g,_⟩ := A.boot
  have start := stopTime g h
  let i := (2*t+4-lo)/2 + 1
  have yes (b : ℕ) (u : b<i) : hasPair (lo+2*b) := by
    by_contra fail
    unfold i at u
    exact missing ⟨lo+2*b,⟨by omega,by omega,fail⟩,by omega⟩
  obtain ⟨a,y,v,r,_⟩ := reach L A i yes
  have b := stopTime r h
  unfold i at v
  omega

theorem forced {n : ℕ} (h : firstBad n) : ∃ t, halt m s t := by
  have low : lo≤n := by
    by_contra! tooEarly
    exact A.earlier _ tooEarly h.1
  have lower := A.size
  have even := A.even
  have en := h.1.2.1
  let i := (n-lo)/2
  have value : lo+2*i=n := by unfold i;omega
  have ok (a : ℕ) (u : a<i) : hasPair (lo+2*a) := by
    by_contra fail
    exact h.2 (lo+2*a) (by omega) ⟨by omega,by omega,fail⟩
  obtain ⟨t,x,_,r,e⟩ := reach L A i ok
  rw [value] at e
  exact along r ((finish L (by omega) en e).2 h.1.2.2)

omit L A in
theorem minimum [DecidablePred bad] (h : ∃ n, bad n) : firstBad (Nat.find h) := by
  classical
  exact ⟨Nat.find_spec h,fun _ v => Nat.find_min h v⟩

theorem least {t : ℕ} (h : halt m s t) : ∃ n, firstBad n ∧ n≤2*t+4 := by
  classical
  obtain ⟨n,u,v⟩ := bound L A h
  have ex : ∃ b, bad b := ⟨n,u⟩
  exact ⟨Nat.find ex,minimum ex,le_trans (Nat.find_min' ex u) v⟩

theorem iffBad : (∃ t, halt m s t) ↔ ∃ n, bad n := by
  classical
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨n,u,_⟩ := bound L A h
    exact ⟨n,u⟩
  intro h
  exact forced L A (minimum h)

end TM17.Cut
#print axioms TM17.Cut.forced
#print axioms TM17.Cut.least
#print axioms TM17.Cut.iffBad
