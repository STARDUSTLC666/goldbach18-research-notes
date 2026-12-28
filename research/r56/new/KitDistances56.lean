import KitFar56
/-! Exact set of possible two-sample distances, even past an
arbitrary lower cutoff. One endpoint is prime, the other has residue 2
modulo 7 and has an explicit proper divisor. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Port56.Kit
variable {x y d : ℕ}

lemma detect_gap (lo : 8≤x) (lt : x<y) (diff : ¬(x.Prime ↔ y.Prime))
    (dvd : 60 ∣ y-x) (one : (¬x.Prime ∧ 7 ∣ x-2) ∨ (¬y.Prime ∧ 7 ∣ y-2)) :
    catches {x,y} := by
  apply assisted
  intro a ha
  obtain ⟨l,r⟩ := Finset.mem_Icc.mp ha
  by_cases eq : a=7
  · subst a
    rcases one with ⟨pr,u⟩|⟨pr,u⟩
    · exact ⟨2,by simp,x,by simp,by decide,by omega,u,fun e => pr (e.mp Nat.prime_two)⟩
    exact ⟨2,by simp,y,by simp,by decide,by omega,u,fun e => pr (e.mp Nat.prime_two)⟩
  refine ⟨x,by simp,y,by simp,by omega,lt,?_,diff⟩
  have : a≤6 := by omega
  exact dvd_trans (show a ∣ 60 by interval_cases a <;> decide) dvd

lemma prime_residue {r u v : ℕ} (pr : r.Prime) (hi : 7<r)
    (a : ¬7 ∣ u) (b : 0<v) (c : v<r) (B : ℕ) :
    ∃ p : ℕ, B<p ∧ p.Prime ∧ p ≡ u [MOD 7] ∧ p ≡ v [MOD r] := by
  have seven : Nat.Prime 7 := by decide
  obtain ⟨z,h,g⟩ := Nat.chineseRemainder ((Nat.coprime_primes seven pr).mpr hi.ne) u v
  have cp : z.Coprime (7*r) := by
    apply Nat.Coprime.mul_right
    · apply Nat.Coprime.symm
      apply seven.coprime_iff_not_dvd.mpr
      intro dv
      exact a (Nat.modEq_zero_iff_dvd.mp (h.symm.trans dv.modEq_zero_nat))
    apply Nat.Coprime.symm
    apply pr.coprime_iff_not_dvd.mpr
    intro dv
    exact c.not_ge (Nat.le_of_dvd b (Nat.modEq_zero_iff_dvd.mp (g.symm.trans dv.modEq_zero_nat)))
  obtain ⟨p,e,t,o⟩ := Nat.forall_exists_prime_gt_and_modEq B (by omega) cp
  exact ⟨p,e,t,(o.of_dvd (dvd_mul_right 7 r)).trans h,
    (o.of_dvd (dvd_mul_left r 7)).trans g⟩

theorem every_distance (B : ℕ) (pos : 0<d) (dvd : 60 ∣ d) :
    d ∈ distances B := by
  obtain ⟨r,big,pr⟩ := Nat.exists_infinite_primes (d+8)
  by_cases f : 7 ∣ d+2
  · have cp : ¬7 ∣ 6*d+2 := by omega
    obtain ⟨p,high,p',a,b⟩ := prime_residue pr (by omega) cp
      (v:=r-d) (by omega) (by omega) (B+r+d)
    have dv : r ∣ p+d := by
      have e := b.add_right d
      rw [Nat.sub_add_cancel (show d≤r by omega)] at e
      exact Nat.modEq_zero_iff_dvd.mp (e.trans (dvd_refl r).modEq_zero_nat)
    have no : ¬(p+d).Prime := by
      intro h
      rcases (Nat.dvd_prime h).mp dv with e|e <;> omega
    have res : 7 ∣ p+d-2 := by unfold Nat.ModEq at a;omega
    exact ⟨p,p+d,by omega,by omega,by omega,by omega,
      detect_gap (by omega) (by omega) (fun e => no (e.mp p')) (by simpa using dvd)
        (.inr ⟨no,res⟩)⟩
  obtain ⟨p,high,p',a,b⟩ := prime_residue pr (by omega) f pos (by omega) (B+r+d)
  have dv := (Nat.modEq_iff_dvd' (show d≤p by omega)).mp b.symm
  have no : ¬(p-d).Prime := by
    intro h
    rcases (Nat.dvd_prime h).mp dv with e|e <;> omega
  have res : 7 ∣ p-d-2 := by unfold Nat.ModEq at a;omega
  exact ⟨p-d,p,by omega,by omega,by omega,by omega,
    detect_gap (by omega) (by omega) (fun e => no (e.mpr p'))
      (by rw [show p-(p-d)=d by omega];exact dvd) (.inl ⟨no,res⟩)⟩

theorem distances_iff (B d : ℕ) : d ∈ distances B ↔ 0<d ∧ 60 ∣ d := by
  constructor
  · rintro ⟨x,y,lo,_,lt,rfl,h⟩
    exact ⟨by omega,(period_gcd lo lt h).2.1⟩
  exact fun h => every_distance B h.1 h.2

end Goldbach18.Port56.Kit
#print axioms Goldbach18.Port56.Kit.distances_iff
