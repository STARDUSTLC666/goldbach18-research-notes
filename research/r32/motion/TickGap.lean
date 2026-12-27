import TickBound
/-! Polynomially spaced observation windows. None of their endpoints
requires computing a prime predicate, turn cost or previous trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 16000
namespace New18.Tick
open Orbit
variable {p q s t n k m : ℕ}

lemma witness (h : Winning p q) : 2≤p := by
  obtain ⟨_,_,a,_,_,l⟩ := h
  exact a.two_le.trans l

lemma beyond (h : Winning p q) (bad : ¬(p.Prime ∧ q.Prime)) :
    Winning (p-1) (q+1) := by
  obtain ⟨a,b,x,y,e,l⟩ := h
  have := x.two_le
  have lt : a < p := by
    by_contra no
    exact bad ⟨by rwa [show p=a by omega],by rwa [show q=b by omega]⟩
  exact ⟨a,b,x,y,by omega,by omega⟩

lemma ahead (u : run step blank s = pair p q) (h : 2≤p) : bit (s+3)=false := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  rw [bit,full_run,run_add,u]
  rfl

theorem next_zero (a : run step blank s = pair p q) (w : Winning p q)
    (hq : 2≤q) (l : s≤t) (b : t < s+layer p q) :
    ∃ y, t < y ∧ y ≤ t+4*(p+q)^3+3 ∧ bit y=false := by
  induction p using Nat.strong_induction_on generalizing q s with
  | ind p ih =>
    have h := witness w
    have z := turn_le h hq rfl
    have after := turn_time h hq
    have eq : layer p q = turn p q + if p.Prime ∧ q.Prime then 0 else layer (p-1) (q+1) := by
      obtain ⟨j,rfl⟩ : ∃ j, p=j+2 := ⟨p-2,by omega⟩
      rw [layer,show j+2-1=j+1 by omega]
    rw [eq] at b
    have u := join (show At blank (pair p q) s from a) after
    by_cases ok : p.Prime ∧ q.Prime
    · rw [ite_eq_left ok] at u b
      exact ⟨s+turn p q+3,by omega,by omega,ahead u (by omega)⟩
    rw [ite_eq_right ok] at u b
    have v := beyond w ok
    by_cases e : t < s+turn p q
    · exact ⟨s+turn p q+3,by omega,by omega,ahead u (witness v)⟩
    have r := ih (p-1) (by omega) (s:=s+turn p q) (q:=q+1) u v
      (by omega) (by omega) (by omega)
    rwa [show p-1+(q+1)=p+q by omega] at r

lemma lower_schedule (pr : Prior k) : 2*k^4 ≤ 3*schedule k := by
  obtain ⟨a,v,h⟩ := climb k pr
  have eq : run step blank (schedule k) = pair (2*k+2) 2 := arrive pr
  have l : a ≤ schedule k := by
    by_contra! lt
    exact safe_before_O ordinary_checked lt (t:=schedule k) le_rfl
      (by rw [eq];rfl) (eq.trans v.symm)
  omega

lemma active (ht : 26≤t) :
    ∃ k, schedule k ≤ t ∧ t < schedule (k+1) := by
  have h : ∃ j, t<schedule j := ⟨t+1, by
    have l : t+1≤schedule (t+1) := increasing.id_le _
    omega⟩
  have a := Nat.find_spec h
  cases e : Nat.find h with
  | zero => rw [e,schedule] at a;omega
  | succ k =>
    rw [e] at a
    exact ⟨k,le_of_not_gt (Nat.find_min h (by omega)),a⟩

theorem detect (ht : 26≤t) (past : ∀ n, n%2=0 → 4≤n →
    2*((n-4)/2)^4 ≤ 3*t → Represents n) :
    ∃ k y, 2*k^4 ≤ 3*t ∧ t < y ∧ y ≤ t+4*(2*k+4)^3+3 ∧ bit y=false := by
  obtain ⟨k,l,b⟩ := active ht
  have pr : Prior k := by
    by_contra no
    obtain ⟨r,v,f⟩ := bad_before no
    have a := lower_schedule (k:=r) f.2.2.2
    have h := increasing v
    apply f.2.2.1
    apply past _ (by omega) (by omega)
    rw [show (2*r+4-4)/2=r by omega]
    omega
  have x := lower_schedule pr
  have w : Winning (2*k+2) 2 := by
    obtain ⟨a,b,pa,pb,e⟩ := past (2*k+4) (by omega) (by omega) (by
      rw [show (2*k+4-4)/2=k by omega]
      omega)
    have := pb.two_le
    exact ⟨a,b,pa,pb,by omega,by omega⟩
  rw [schedule] at b
  obtain ⟨y,h,i,z⟩ := next_zero (arrive pr) w (by decide) l b
  exact ⟨k,y,by omega,h,i,z⟩
end New18.Tick
#print axioms New18.Tick.next_zero
#print axioms New18.Tick.detect
