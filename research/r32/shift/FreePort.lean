import TailDistance
/-! The first division port of the earlier-residue core. Neither D0 nor
E1 is fixed. The core may even use an arbitrary number of states. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SesameDown.Window
open Speed Penultimate

variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q r s t : ℕ}

theorem port_tail (d e : Fin k) (p q : ℕ) :
    Tail (fun u => first d e p (q+u)) ((q:ℤ)+(p / p.minFac : ℕ)) := by
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · simp only [first,decide_eq_true_eq];omega
  · intro u i hi
    simp only [first,decide_eq_decide];omega
  intro u i hi
  simp only [first,decide_eq_true_eq];omega

/-- Even before the terminal rules are imposed, the shifting target
needs the head to return to a newly written left boundary. -/
theorem physical_shift {d e : Fin k} (hp : 2 ≤ p) (hq : 2 ≤ q)
    (path : run M (first d e p q) t = some (pair o (p-1) (q+1))) :
    p+4-p/p.minFac ≤ t := by
  have jp : 0 < p/p.minFac := Nat.div_pos (Nat.minFac_le (show 0 < p by omega)) (Nat.minFac_pos p)
  have jl : p/p.minFac ≤ p := Nat.div_le_self _ _
  obtain ⟨u,_,_,far⟩ := travel path
  by_contra! early
  let i := (p:ℤ)+q+2+2*u-t
  have top : (pair o (p-1) (q+1)).2 ((p:ℤ)+q+2) = true := by
    simp only [pair,decide_eq_true_eq];omega
  have read := far i (by unfold i;omega)
  rw [show i+t-2*u=(p:ℤ)+q+2 by unfold i;omega,top] at read
  simp only [first,eq_comm (a:=true),decide_eq_true_eq] at read
  have zero : u=0 := by unfold i at *;omega
  subst u
  have l := far (-(t:ℤ)) (.inr (.inl le_rfl))
  have f : (pair o (p-1) (q+1)).2 0 = true := by simp [pair]
  rw [show -(t:ℤ)+t-2*(↑(0:ℕ):ℤ)=0 by omega,f] at l
  simp only [first,eq_comm (a:=true),decide_eq_true_eq] at l
  unfold i at *
  omega

theorem push_tail {x : ℕ → Config k} {A : ℤ} (v : Tail x A) (pos : 1 < A)
    (w d : Bool) (j : Fin k) :
    Tail (fun u => push (x u) w d j) (A - if d then 1 else -1) := by
  let h : ℤ := if d then 1 else -1
  have dr : h=1 ∨ h= -1 := by cases d <;>simp [h]
  refine ⟨fun _ => rfl,?_,?_,?_⟩
  · simp [push,v.last,show A≠0 by omega]
  · intro u i hi
    simp only [push]
    rw [v.same u _ (by omega)]
  intro u i hi
  simp only [push]
  rw [ite_eq_right (show i+(if d=true then (1:ℤ) else -1)≠0 by omega)]
  rw [v.more u _ (by omega)]
  omega

variable (c : Penultimate M) (laws : pairRules M c.qO)
include laws

theorem kernel_laws : Laws M c.qO c.qC :=
  ⟨laws,fun q _ => c.stop_one q,c.halted⟩

/-- A lower bound after one arbitrary D0 action, with an extra two
steps when its direction is left. The step count includes D0. -/
theorem port_bound (hp : p.Prime) (hq : 2 ≤ q) (hr : 1 ≤ r) (hs : 2 ≤ s)
    (path : run M (first c.qD c.qE p q) t = some (pair c.qO r s)) :
    ∃ w d j, act M c.qD false = some (w,d,j) ∧
    q+(r+s)+4 + (if d then 0 else 2) + (if p+q < r+s then 1 else 0) ≤ t := by
  have hp2 := hp.two_le
  have bad : ¬ Clear p q r s := fun e => e.2.2 p e.2.1 le_rfl hp
  have div : p / p.minFac = 1 := by rw [hp.minFac_eq,Nat.div_self hp.pos]
  have blank (u : ℕ) : (first c.qD c.qE p u).2 0 = false := by
    simp only [first,div,decide_eq_false_iff_not];omega
  cases t with
  | zero =>
    have e := blank q
    rw [Option.some.inj (show some (first c.qD c.qE p q) = _ from path)] at e
    simp [pair] at e
  | succ n =>
    obtain ⟨w,d,j,eq,g⟩ := advance path
    rw [blank] at eq
    have st (u : ℕ) : (first c.qD c.qE p u).1 = c.qD := by simp [first,hp]
    rw [st] at eq
    refine ⟨w,d,j,eq,?_⟩
    let x := fun u => push (first c.qD c.qE p (q+u)) w d j
    have fail : ¬∀ u : ℕ, run M (x u) n = some (pair c.qO r (s+u)) := by
      intro replay
      apply bad
      apply stable_clear (kernel_laws c laws) (by omega) hq hr hs
      refine ⟨0,fun u _ => (c.first_port p (q+u) hp2).trans ⟨n+1,by omega,?_⟩⟩
      rw [Nat.add_comm n 1, run_add]
      change (step M (first c.qD c.qE p (q+u))).bind _ = _
      let y := first c.qD c.qE p (q+u)
      change ((act M y.1 (y.2 0)).map fun m => push y m.1 m.2.1 m.2.2).bind _ = _
      unfold y
      rw [blank,st,eq]
      exact replay u
    have u := push_tail (port_tail c.qD c.qE p q) (by omega) w d j
    obtain ⟨lo,critical⟩ := distance u (pair_tail c.qO r s) g fail
    rw [div] at lo critical
    by_cases big : p+q < r+s
    · rw [ite_eq_left big]
      by_contra! fast
      obtain ⟨h,e,m,_⟩ := critical (by cases d <;> simp at lo fast ⊢ <;> omega)
      have top : (pair c.qO r (s+0)).2 0 = true := by simp [pair]
      have val := m (by cases d <;>simp at e <;>omega)
      rw [top] at val
      symm at val
      cases d <;> simp [push,first,div] at e val <;> split_ifs at val <;> omega
    rw [ite_eq_right big]
    cases d <;>simp at lo ⊢ <;>omega

theorem port_shift (hp : p.Prime) (hq : 2 ≤ q)
    (path : run M (first c.qD c.qE p q) t = some (pair c.qO (p-1) (q+1))) :
    p+2*q+4 ≤ t := by
  have := hp.two_le
  obtain ⟨_,d,_,_,h⟩ := port_bound c laws hp hq (by omega) (by omega) path
  split_ifs at h <;> omega

theorem port_merge (hp : p.Prime) (hq : 2 ≤ q)
    (path : run M (first c.qD c.qE p q) t = some (pair c.qO (p+q) 2)) :
    p+2*q+7 ≤ t := by
  obtain ⟨_,d,_,_,h⟩ := port_bound c laws hp hq (by omega) le_rfl path
  split_ifs at h <;> omega

end SesameDown.Window
#print axioms SesameDown.Window.physical_shift
#print axioms SesameDown.Window.port_bound
#print axioms SesameDown.Window.port_shift
#print axioms SesameDown.Window.port_merge
