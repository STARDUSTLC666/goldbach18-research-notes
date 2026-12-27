import AllExit
import Trials18
/-! A controller which applies the ordinary rule to all pairs. It
keeps the unit halt. The linker writes a one between the trials. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 30000
namespace SesameDown.Resume
open Penultimate Window
abbrev Op := Option (Move 18)

def bridge (j b : Op) (viaJ : Bool) : Ten where
  d := some (true,true,14)
  e := if viaJ then some (true,false,9) else some (true,true,3)
  j := j
  o := some (false,false,15)
  p0 := some (true,false,16)
  p1 := some (true,false,15)
  q0 := b
  q1 := some (false,false,17)
  r0 := some (false,true,14)
  r1 := some (true,false,17)

variable (j b : Op) (viaJ : Bool)
abbrev B := (bridge j b viaJ).table

theorem continued : Continue (bridge j b viaJ).core := by
  cases viaJ
  · exact .inl rfl
  exact .inr rfl

def ready (p q : ℕ) : Tape 18 :=
  R 14 (one (q+1) (false::one (p+1) [false])) []

theorem link {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    reaches (B j b viaJ) (pair 14 p q) (view (ready p q)) := by
  let c := (bridge j b viaJ).core
  have d : act (B j b viaJ) 3 false=some (true,true,14) := rfl
  have a := exit c (continued j b viaJ) hp [] (one (q+1) [false])
  have x := Go.stepR d (one p [false]) (one (q+1) [false])
  have z := exit c (continued j b viaJ) hq (one (p+1) [false]) []
  have y := Go.stepR d (one q (false::one (p+1) [false])) []
  rw [←view_pairTape (e:=14) (p:=p) (q:=q) allZero_nil (allZero_cons allZero_nil)]
  exact (((a.trans_run (Run.ofGo x)).trans_run z.run).trans_run (Run.ofGo y)).reaches

theorem restore {p : ℕ} (q : ℕ) (hp : 1 ≤ p) :
    run (B j b viaJ) (view (ready p q)) (p+q+5) =
      some (pair 14 (p-1) (q+1)) := by
  obtain ⟨u,rfl⟩ : ∃ u, p=u+1 := ⟨p-1,by omega⟩
  have l : act (B j b viaJ) 15 true=some (true,false,15) := rfl
  have r : act (B j b viaJ) 17 true=some (true,false,17) := rfl
  have a : Go (B j b viaJ) 1 (ready (u+1) q)
      (L 15 (one (q+1) (false::one (u+2) [false])) [false]) := by rfl
  have w := Go.sweepL l (q+1) (false::one (u+2) [false]) [false]
  have z : Go (B j b viaJ) 2 (L 15 (false::one (u+2) [false]) (one (q+1) [false]))
      (L 17 (one (u+1) [false]) (false::one (q+2) [false])) := by rfl
  have v := Go.sweepL r (u+1) [false] (false::one (q+2) [false])
  have f : Go (B j b viaJ) 1
      (L 17 [false] (one (u+1) (false::one (q+2) [false])))
      (pairTape 14 u (q+1) [false] [false]) := by rfl
  have h := iterate_sound ((((a.plus w).plus z).plus v).plus f)
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at h
  rw [Nat.add_sub_cancel,show u+1+q+5=1+(q+1)+2+(u+1)+1 by omega]
  exact h

theorem all_shift {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    reaches (B j b viaJ) (pair 14 p q) (pair 14 (p-1) (q+1)) :=
  (link j b viaJ hp hq).trans ⟨p+q+5,by omega,restore j b viaJ q (by omega)⟩

theorem ordinary {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (_n : ¬ (p.Prime ∧ q.Prime)) :
    reaches (B j b viaJ) (pair 14 p q) (pair 14 (p-1) (q+1)) :=
  all_shift j b viaJ hp hq

theorem unit (q : ℕ) : reaches (B j b viaJ) (pair 14 1 q) (output 2 (q+1)) :=
  (bridge j b viaJ).core.stop_one q

theorem halt (n : ℕ) : step (B j b viaJ) (output 2 n)=none :=
  (bridge j b viaJ).core.halted n

end SesameDown.Resume
#print axioms SesameDown.Resume.link
#print axioms SesameDown.Resume.restore
#print axioms SesameDown.Resume.all_shift
#print axioms SesameDown.Resume.ordinary
#print axioms SesameDown.Resume.unit
#print axioms SesameDown.Resume.halt
