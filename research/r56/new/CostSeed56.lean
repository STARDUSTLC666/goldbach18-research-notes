import CostTransfer56
/-! Startup for all routed tables, including readers rejecting 2.
The first probe after six steps has a single extra one on its left.
A rejection regenerates it on the next even input. -/
set_option autoImplicit false
set_option maxHeartbeats 1000000
namespace Goldbach18.Port56
open Cross49
variable {f : Plug} {p n a t i : ℕ}

def probe (a : ℕ) := view (input a [true,false,false] [false,false])

lemma probe_trim (a : ℕ) : view (input a [true] [false,false])=probe a := by
  apply Prod.ext
  · rfl
  funext j
  cases j with
  | ofNat k => cases k <;> rfl
  | negSucc k =>
    cases k with
    | zero => rfl
    | succ k =>
      cases k with
      | zero => rfl
      | succ k =>
        exact (allZero_nil k).trans (allZero_zero 2 allZero_nil k).symm

lemma beginProbe (f : Plug) : run (board f) (blank 5) 6=some (probe 0) := by
  have h : Go (board f) 6 (R 5 (zero 6 []) (zero 4 []))
      (input 0 [true,false,false] [false,false]) := rfl
  rw [←empty]
  exact iterate_sound h

lemma increaseProbe (f : Plug) (a : ℕ) :
    Go (board f) 10 (bad a [true,false,false] [false,false])
      (input (a+2) [true] [false,false]) := rfl

namespace Clock
variable (c : Clock f)

theorem skip (a : ℕ) (h : ¬c.passes (a+2)) :
    run (board f) (probe a) (2*a+18)=some (probe (a+2)) := by
  have g := (c.no a [true,false,false] [false,false] h).plus (increaseProbe f a)
  rw [←probe_trim (a+2)]
  exact iterate_sound (g.time (by omega))

theorem open_probe (a : ℕ) (h : c.passes (a+2)) :
    run (board f) (probe a) (4*a+26)=some (pair 14 (a+2) 2) := by
  have g := (c.yes a [true,false,false] [false,false] h).plus (combined f 0 (a+2) [] [])
  have e := iterate_sound (g.time (m:=4*a+26) (by omega))
  rwa [Nat.zero_add,view_pairTape (allZero_cons allZero_nil) allZero_nil] at e

theorem through (r : ℕ) (h : ∀ i, i<r → ¬c.passes (2*i+2)) :
    run (board f) (blank 5) (6+2*r*(r+8))=some (probe (2*r)) := by
  induction r with
  | zero => exact beginProbe f
  | succ r ih =>
    have x := ih (fun i l => h i (by omega))
    have y := c.skip (2*r) (h r (by omega))
    rw [show 6+2*(r+1)*(r+1+8)=6+2*r*(r+8)+(2*(2*r)+18) by ring,
      show 2*(r+1)=2*r+2 by omega,run_add,x]
    exact y

theorem launch_even (r : ℕ) (h : ∀ i, i<r → ¬c.passes (2*i+2))
    (yes : c.passes (2*r+2)) :
    run (board f) (blank 5) (2*r^2+24*r+32)=some (pair 14 (2*r+2) 2) := by
  rw [show 2*r^2+24*r+32=6+2*r*(r+8)+(4*(2*r)+26) by ring,run_add,c.through r h]
  exact c.open_probe (2*r) yes

include c in
lemma probe_floor (e : run (board f) (probe a) t=some (output 17 n)) :
    a+4 ≤ n := by
  induction t using Nat.strong_induction_on generalizing a with
  | ind t ih =>
    by_cases h : c.passes (a+2)
    · obtain ⟨j,_,w⟩ := after (halt f _) e (c.open_probe a h)
      obtain ⟨k,v⟩ := c.asTest.progress.finish (p:=a+2) (q:=2) (by omega) le_rfl w (halt f _)
      have := Unit51.length_eq v
      omega
    obtain ⟨j,y,w⟩ := after (halt f _) e (c.skip a h)
    have := ih j (by omega) w
    omega

theorem start_iff : run (board f) (blank 5) t=some (pair 14 2 2) ↔
    c.passes 2 ∧ t=32 := by
  constructor
  · intro g
    have yes : c.passes 2 := by
      by_contra h
      have w : run (board f) (blank 5) (t+(18+6))=some (output 17 4) := by
        rw [run_add _ _ t,g]
        change run (board f) (pair 14 2 2) (18+6)=_
        rw [run_add,c.first le_rfl le_rfl h]
        exact unit f 3
      have afterOne := c.through 1 (by
        intro i l
        rw [show i=0 by omega]
        exact h)
      obtain ⟨j,_,u⟩ := after (halt f 4) w afterOne
      have := c.probe_floor u
      omega
    refine ⟨yes,?_⟩
    have m := c.start32 yes
    rcases le_total t 32 with e|e
    · obtain ⟨d,z⟩ := Nat.exists_eq_add_of_le e
      have a : run (board f) (pair 14 2 2) d=some (pair 14 2 2) := by
        have w : run (board f) (blank 5) (t+d)=some (pair 14 2 2) := by rw [←z]; exact m
        rw [run_add,g] at w
        exact w
      have := c.asTest.progress.unique (by decide) le_rfl a
        (show run (board f) (pair 14 2 2) 0=some (pair 14 2 2) from rfl)
      omega
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le e
    rw [run_add,m] at g
    change run (board f) (pair 14 2 2) d=some (pair 14 2 2) at g
    have := c.asTest.progress.unique (by decide) le_rfl g
      (show run (board f) (pair 14 2 2) 0=some (pair 14 2 2) from rfl)
    omega
  rintro ⟨h,rfl⟩
  exact c.start32 h

end Clock
end Goldbach18.Port56
#print axioms Goldbach18.Port56.Clock.launch_even
#print axioms Goldbach18.Port56.Clock.start_iff
