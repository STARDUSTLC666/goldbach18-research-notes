import ShiftBoth
import NoFastShift
/-! If all pairs follow the decrement branch, the entire relation of
positive pair reachability is fixed. No first-return convention is used. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace SesameDown.Resume

structure Downward {k : ℕ} (M : Machine k) (o z : Fin k) : Prop where
  lower : ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
    reaches M (pair o p q) (pair o (p-1) (q+1))
  end_one : ∀ q : ℕ, 2 ≤ q → reaches M (pair o 1 q) (output z (q+1))
  stop : ∀ n : ℕ, step M (output z n) = none

namespace Downward
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s : ℕ} (a : Downward M o z)
include a

theorem finish (hp : 1 ≤ p) (hq : 2 ≤ q) :
    reaches M (pair o p q) (output z (p+q)) := by
  induction p,hp using Nat.le_induction generalizing q with
  | base => rw [Nat.add_comm];exact a.end_one q hq
  | succ p hp ih =>
    rw [show p+1+q=p+(q+1) by omega]
    exact (a.lower (p+1) q (by omega) hq).trans (ih (by omega))

theorem descend (hr : 1 ≤ r) (hq : 2 ≤ q) (eq : p+q=r+s) (lt : r<p) :
    reaches M (pair o p q) (pair o r s) := by
  induction p,lt using Nat.le_induction generalizing q with
  | base =>
    rw [show s=q+1 by omega]
    exact a.lower (r+1) q (by omega) hq
  | succ p hp ih =>
    exact (a.lower (p+1) q (by omega) hq).trans (ih (by omega) (by omega))

theorem sum_eq (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (g : reaches M (pair o p q) (pair o r s)) : p+q=r+s := by
  have h := Speed.terminal_eq (a.finish hp hq) (g.trans (a.finish hr hs)) (a.stop _) (a.stop _)
  have e := congrArg (fun v : Config k => v.2 (max (p+q) (r+s):ℕ)) h
  simp only [output,decide_eq_decide] at e
  omega

theorem no_return (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬reaches M (pair o p q) (pair o p q) := by
  rintro ⟨t,pos,g⟩
  obtain ⟨n,_,f⟩ := a.finish hp hq
  have later : run M (pair o p q) (n+t)=none := by
    have stop : run M (output z (p+q)) 1=none := a.stop _
    rw [run_add,f]
    change run M (output z (p+q)) t=none
    rw [show t=1+(t-1) by omega,run_add,stop]
    rfl
  rw [Nat.add_comm,run_add,g] at later
  change run M (pair o p q) n=none at later
  rw [f] at later
  contradiction

theorem iff_pair (hp : 1 ≤ p) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s) :
    reaches M (pair o p q) (pair o r s) ↔ p+q=r+s ∧ r<p := by
  refine ⟨fun path => ?_,fun v => a.descend hr hq v.1 v.2⟩
  have e := a.sum_eq hp hq hr hs path
  refine ⟨e,?_⟩
  rcases lt_trichotomy r p with low|eq|high
  · exact low
  · subst r
    rw [show s=q by omega] at path
    exact False.elim (a.no_return hp hq path)
  exact False.elim (a.no_return hp hq (path.trans (a.descend hp hs e.symm high)))

end Downward
variable (j b : Op) (viaJ : Bool)

theorem laws : Downward (B j b viaJ) 14 2 :=
  ⟨fun _ _ hp hq => all_shift j b viaJ hp hq,fun q _ => unit j b viaJ q,halt j b viaJ⟩

theorem exact_unit (q : ℕ) :
    run (B j b viaJ) (pair 14 1 q) 2=some (output 2 (q+1)) := by
  have u : Go (B j b viaJ) 2 (pairTape 14 1 q [] [])
      (R 2 [true,false] (false::one (q+1) [])) := by rfl
  have v : Go (Speed.fast none).table 2 (pairTape 14 1 q [] [])
      (R 2 [true,false] (false::one (q+1) [])) := by rfl
  have h := Speed.unit_rule (Speed.fast none) q
  rw [←view_pairTape (e:=14) (p:=1) (q:=q) allZero_nil allZero_nil,iterate_sound v] at h
  rw [←view_pairTape (e:=14) (p:=1) (q:=q) allZero_nil allZero_nil,iterate_sound u]
  exact h

theorem absent {p q : ℕ} (hp : 1 ≤ p) (hq : 2 ≤ q) :
    ¬reaches (B j b viaJ) (pair 14 p q) (pair 14 (p+q) 2) := by
  intro g
  have h := (laws j b viaJ).sum_eq hp hq (by omega) (by omega) g
  omega

theorem not_challenge : ¬pairRules (B j b viaJ) 14 := by
  intro h
  exact absent j b viaJ (by decide) (by decide)
    ((h 2 2 le_rfl le_rfl).1 ⟨Nat.prime_two,Nat.prime_two⟩)

end SesameDown.Resume
#print axioms SesameDown.Resume.Downward.finish
#print axioms SesameDown.Resume.Downward.iff_pair
#print axioms SesameDown.Resume.laws
#print axioms SesameDown.Resume.exact_unit
#print axioms SesameDown.Resume.absent
#print axioms SesameDown.Resume.not_challenge
