import JoinResidue
import ShiftOrder
/-! E is identified with N, and the freed state is placed at index zero.
The 1-action of the initial state may be arbitrary. -/
set_option autoImplicit false
set_option maxHeartbeats 4200000
set_option maxRecDepth 30000
namespace SesameDown.Resume.Joined
open Penultimate
variable (v : Op)

def machine : Machine 18 := ![
    (some (true,false,14),v),
    (some (false,false,12),some (false,true,1)),
    (none,some (true,true,3)),
    (some (true,true,14),some (false,true,1)),
    (some (true,true,4),some (true,true,10)),
    (some (false,true,5),some (true,false,12)),
    (some (false,false,6),some (true,false,7)),
    (some (false,false,7),some (false,false,8)),
    (some (false,true,4),some (true,true,11)),
    (some (true,true,3),some (true,true,2)),
    (some (true,true,13),some (true,true,3)),
    (some (false,true,11),some (true,true,5)),
    (some (true,false,6),some (true,true,1)),
    (some (false,true,13),some (false,true,1)),
    (some (false,false,15),some (false,true,9)),
    (some (true,false,16),some (true,false,15)),
    (some (true,false,4),some (false,false,17)),
    (some (false,true,14),some (true,false,17))]

def core : Penultimate (machine v) where
  qA := 4
  qB := 1
  qC := 2
  qD := 3
  qE := 13
  qF := 5
  qG := 6
  qH := 7
  qI := 8
  qJ := 9
  qK := 10
  qL := 11
  qM := 12
  qN := 13
  qO := 14
  cA0 := rfl
  cA1 := rfl
  cB0 := rfl
  cB1 := rfl
  cC0 := rfl
  cC1 := rfl
  cD1 := rfl
  cE0 := rfl
  cF0 := rfl
  cF1 := rfl
  cG0 := rfl
  cG1 := rfl
  cH0 := rfl
  cH1 := rfl
  cI0 := rfl
  cI1 := rfl
  cJ1 := rfl
  cK0 := rfl
  cK1 := rfl
  cL0 := rfl
  cL1 := rfl
  cM0 := rfl
  cM1 := rfl
  cN0 := rfl
  cN1 := rfl
  cO1 := rfl

theorem link {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    reaches (machine v) (pair 14 p q) (view (ready p q)) := by
  let c := core v
  have d : act (machine v) 3 false=some (true,true,14) := rfl
  have a := joined c rfl hp [] (one (q+1) [false])
  have x := Go.stepR d (one p [false]) (one (q+1) [false])
  have z := joined c rfl hq (one (p+1) [false]) []
  have y := Go.stepR d (one q (false::one (p+1) [false])) []
  rw [←view_pairTape (e:=14) (p:=p) (q:=q) allZero_nil (allZero_cons allZero_nil)]
  exact (((a.trans_run (Run.ofGo x)).trans_run z.run).trans_run (Run.ofGo y)).reaches

theorem restore {p : ℕ} (q : ℕ) (hp : 1 ≤ p) :
    run (machine v) (view (ready p q)) (p+q+5) =
      some (pair 14 (p-1) (q+1)) := by
  obtain ⟨u,rfl⟩ : ∃ u, p=u+1 := ⟨p-1,by omega⟩
  have l : act (machine v) 15 true=some (true,false,15) := rfl
  have r : act (machine v) 17 true=some (true,false,17) := rfl
  have a : Go (machine v) 1 (ready (u+1) q)
      (L 15 (one (q+1) (false::one (u+2) [false])) [false]) := by rfl
  have w := Go.sweepL l (q+1) (false::one (u+2) [false]) [false]
  have z : Go (machine v) 2 (L 15 (false::one (u+2) [false]) (one (q+1) [false]))
      (L 17 (one (u+1) [false]) (false::one (q+2) [false])) := by rfl
  have scan := Go.sweepL r (u+1) [false] (false::one (q+2) [false])
  have f : Go (machine v) 1
      (L 17 [false] (one (u+1) (false::one (q+2) [false])))
      (pairTape 14 u (q+1) [false] [false]) := by rfl
  have h := iterate_sound ((((a.plus w).plus z).plus scan).plus f)
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at h
  rw [Nat.add_sub_cancel,show u+1+q+5=1+(q+1)+2+(u+1)+1 by omega]
  exact h

theorem all_shift {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) :
    reaches (machine v) (pair 14 p q) (pair 14 (p-1) (q+1)) :=
  (link v hp hq).trans ⟨p+q+5,by omega,restore v q (by omega)⟩

theorem ordinary {p q : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (_n : ¬ (p.Prime ∧ q.Prime)) :
    reaches (machine v) (pair 14 p q) (pair 14 (p-1) (q+1)) :=
  all_shift v hp hq

theorem exact_unit (q : ℕ) :
    run (machine v) (pair 14 1 q) 2=some (output 2 (q+1)) := by
  have u : Go (machine v) 2 (pairTape 14 1 q [] [])
      (R 2 [true,false] (false::one (q+1) [])) := by rfl
  have v : Go (Speed.fast none).table 2 (pairTape 14 1 q [] [])
      (R 2 [true,false] (false::one (q+1) [])) := by rfl
  have h := Speed.unit_rule (Speed.fast none) q
  rw [←view_pairTape (e:=14) (p:=1) (q:=q) allZero_nil allZero_nil,iterate_sound v] at h
  rw [←view_pairTape (e:=14) (p:=1) (q:=q) allZero_nil allZero_nil,iterate_sound u]
  exact h

theorem halt (n : ℕ) : step (machine v) (output 2 n) = none :=
  (core v).halted n

theorem laws : Downward (machine v) 14 2 :=
  ⟨fun _ _ hp hq => all_shift v hp hq,fun q _ => (core v).stop_one q,halt v⟩

theorem boot : run (machine v) Speed.blank 20=some (pair 14 2 2) := by
  have e : view (R (0 : Fin 18) [] []) = Speed.blank := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc n => exact allZero_nil n
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => exact allZero_nil n
  have h : Go (machine v) 20 (R 0 [] []) (pairTape 14 2 2 [false] [false]) := by rfl
  have f := iterate_sound h
  rwa [e,view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil)] at f

theorem blank_end : run (machine v) Speed.blank 39=some (output 2 4) ∧
    run (machine v) Speed.blank 40=none := by
  have h : Go (machine v) 17 (pairTape 14 2 2 [false] [false])
      (pairTape 14 1 3 [false,false] [false]) := by rfl
  have f := iterate_sound h
  rw [view_pairTape (allZero_cons allZero_nil) (allZero_cons allZero_nil),
    view_pairTape (allZero_cons (allZero_cons allZero_nil)) (allZero_cons allZero_nil)] at f
  have out : run (machine v) Speed.blank 39=some (output 2 4) := by
    rw [show 39=20+(17+2) by decide,run_add,boot]
    change run (machine v) (pair 14 2 2) (17+2)=_
    rw [run_add,f]
    exact exact_unit v 3
  refine ⟨out,?_⟩
  rw [show 40=39+1 by decide,run_add,out]
  exact halt v 4

theorem no_merge {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬reaches (machine v) (pair 14 p q) (pair 14 (p+q) 2) := by
  intro g
  have h := (laws v).sum_eq hp hq (by omega) (by omega) g
  omega

end SesameDown.Resume.Joined
#print axioms SesameDown.Resume.Joined.boot
#print axioms SesameDown.Resume.Joined.exact_unit
#print axioms SesameDown.Resume.Joined.halt
#print axioms SesameDown.Resume.Joined.ordinary
#print axioms SesameDown.Resume.Joined.laws
#print axioms SesameDown.Resume.Joined.blank_end
#print axioms SesameDown.Resume.Joined.no_merge
