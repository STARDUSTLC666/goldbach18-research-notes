import KitPairs56
/-! Even arbitrarily far out one pair at distance 60 suffices.
No smaller two-sample gap can exclude all seven-control readers. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Port56.Kit
open Finset
variable {x y : ℕ}

theorem period_gcd (lo : 2≤x) (lt : x<y) (h : catches {x,y}) :
    8≤x ∧ 60 ∣ y-x ∧ 60≤y-x := by
  have H := (criterion (S:={x,y}) (by simp;omega)).mp h
  have u := first_six lt H
  omega

theorem certify60 (lo : 8≤x) (pr : x.Prime) (no : ¬(x+60).Prime)
    (res : 7 ∣ x+60-2) : catches {x,x+60} := by
  apply assisted
  intro a ha
  obtain ⟨l,r⟩ := mem_Icc.mp ha
  by_cases eq : a=7
  · subst a
    exact ⟨2,by simp,x+60,by simp,by decide,by omega,res,fun e => no (e.mp Nat.prime_two)⟩
  refine ⟨x,by simp,x+60,by simp,by omega,by omega,?_,fun e => no (e.mp pr)⟩
  rw [show x+60-x=60 by omega]
  have : a≤6 := by omega
  interval_cases a <;> decide

theorem late (B : ℕ) : ∃ x, B<x ∧ x.Prime ∧ ¬(x+60).Prime ∧ catches {x,x+60} := by
  obtain ⟨p,large,pr,e⟩ := Nat.forall_exists_prime_gt_and_modEq (B+61)
    (by decide : 77≠0) (by decide : Nat.Coprime 61 77)
  have eq := (Nat.modEq_iff_dvd' (show 61≤p by omega)).mp e.symm
  have mul : 11 ∣ p+60 := by omega
  have no : ¬(p+60).Prime := by
    intro u
    rcases (Nat.dvd_prime u).mp mul with h|h <;> omega
  exact ⟨p,by omega,pr,no,certify60 (by omega) pr no (by omega)⟩

def distances (B : ℕ) : Set ℕ :=
  {d | ∃ x y, 2≤x ∧ B<x ∧ x<y ∧ y-x=d ∧ catches {x,y}}

theorem min_distance (B : ℕ) : IsLeast (distances B) 60 := by
  constructor
  · obtain ⟨x,lo,_,_,u⟩ := late (B+1)
    exact ⟨x,x+60,by omega,by omega,by omega,by omega,u⟩
  rintro d ⟨x,y,lo,_,lt,rfl,bad⟩
  exact (period_gcd lo lt bad).2.2

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.period_gcd
#print axioms Goldbach18.Port56.Kit.late
#print axioms Goldbach18.Port56.Kit.min_distance
