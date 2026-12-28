import Schedule64
/-! A cross-row schedule for meetings. Every intervening row is visited,
with an explicit bound accumulated from the physical cost of each rise. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60

variable {k p q a b n m d : ℕ} {M : Machine k} {o z : Fin k} {x : Config k}

theorem riseCost (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (eq : p+q+2*(d+1)=a+b) (u : Merge M (pair o p q) (pair o a b)) :
    ∃ t, (d+1)*(p+q+(a+b)+4) ≤ t ∧
      run M (pair o p q) t=some (pair o (a+b-2) 2) ∧
      Merge M (pair o (a+b-2) 2) (pair o a b) := by
  induction d generalizing p q with
  | zero =>
    have g : ¬Silent p q := by
      intro h
      obtain ⟨_,_,_,r,s⟩ := u
      exact collide v hp hq (silent.mp h) ha hb (.inl (by omega)) r s
    have head := nextHead v hp hq g
    have tail := (shift head).mp u
    obtain ⟨t,l,f⟩ := head
    have := grows v hp hq l f
    rw [show a+b-2=p+q by omega]
    exact ⟨t,by omega,f,tail⟩
  | succ d ih =>
    have g : ¬Silent p q := by
      intro h
      obtain ⟨_,_,_,r,s⟩ := u
      exact collide v hp hq (silent.mp h) ha hb (.inl (by omega)) r s
    have head := nextHead v hp hq g
    have tail := (shift head).mp u
    obtain ⟨t,l,f⟩ := head
    have a₁ := grows v hp hq l f
    obtain ⟨w,h,y,r⟩ := ih (p:=p+q) (q:=2) (by omega) le_rfl (by omega) tail
    have e : (d+1+1)*(p+q+(a+b)+4) = 2*(p+q)+6 + (d+1)*(p+q+2+(a+b)+4) := by
      rw [← eq]
      ring
    refine ⟨t+w,?_,by rw [run_add,f];exact y,r⟩
    rw [e]
    exact Nat.add_le_add a₁ h

def crossing (p q a b : ℕ) : ℕ :=
  ((a+b-(p+q))/2)*(p+q+(a+b)+4) + bill (b-2) (a+b-2) 2

/-- A silent target may be used without any extra prefix check: confluence
itself forces the target's row head to be silent. -/
theorem advanceCost (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (h : p+q < a+b) (e : Gap (a+b-2) 2 a ∨ Silent a b)
    (u : Merge M (pair o p q) (pair o a b)) :
    ∃ t, 0 < crossing p q a b ∧ crossing p q a b ≤ t ∧
      run M (pair o p q) t=some (pair o a b) := by
  have par := (classify v hp hq ha hb).mp u
  rw [compatible,Bool.and_eq_true,decide_eq_true_eq] at par
  have parity := par.1
  obtain ⟨d,eq⟩ : ∃ d, p+q+2*(d+1)=a+b := ⟨(a+b-(p+q))/2-1,by omega⟩
  obtain ⟨t,l,f,tail⟩ := riseCost v hp hq ha hb eq u
  have sum : a+b-2+2=a+b := by omega
  have g : Gap (a+b-2) 2 a := by
    rcases e with c|c
    · exact c
    exact noGap (((level v (by omega) le_rfl ha hb sum).mp tail).mpr c)
  obtain ⟨w,_,l',f'⟩ := interval v le_rfl ha (by omega) sum g
  rw [show a+b-2-a=b-2 by omega] at l'
  have pos : 0 < (d+1)*(p+q+(a+b)+4) := Nat.mul_pos (by omega) (by omega)
  unfold crossing
  rw [show (a+b-(p+q))/2=d+1 by omega]
  exact ⟨t+w,by omega,Nat.add_le_add l l',by rw [run_add,f];exact f'⟩

theorem acrossMeeting (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (h : p+q < a+b) (e : Gap (a+b-2) 2 a ∨ Silent a b)
    (r : run M (pair o p q) n=some x) (s : run M (pair o a b) m=some x) :
    m < n ∧ m+crossing p q a b ≤ n ∧ run M (pair o p q) (n-m)=some (pair o a b) := by
  obtain ⟨t,l,g,y⟩ := advanceCost v hp hq ha hb h e ⟨n,m,x,r,s⟩
  have := sync v hp hq r s y
  exact ⟨by omega,by omega,by rwa [show n-m=t by omega]⟩

theorem acrossVisits (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (h : p+q < a+b) (e : Gap (a+b-2) 2 a ∨ Silent a b)
    (r : run M x n=some (pair o p q)) (s : run M x m=some (pair o a b)) :
    n < m ∧ n+crossing p q a b ≤ m ∧ run M (pair o p q) (m-n)=some (pair o a b) := by
  obtain ⟨t,l,g,y⟩ := advanceCost v hp hq ha hb h e (visitsMerge r s)
  have w : run M x (n+t)=some (pair o a b) := by rw [run_add,r];exact y
  have t0 : run M (pair o a b) 0=some (pair o a b) := rfl
  have := lag v ha hb w t0 s t0
  exact ⟨by omega,by omega,by rwa [show m-n=t by omega]⟩

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.riseCost
#print axioms Goldbach18.Rule64.advanceCost
#print axioms Goldbach18.Rule64.acrossMeeting
#print axioms Goldbach18.Rule64.acrossVisits
