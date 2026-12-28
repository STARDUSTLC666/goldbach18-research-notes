import SeedAP56
import Mathlib.Data.Nat.ChineseRemainder
/-! A residue avoiding 0 and T at every prime dividing the period.
This is possible precisely when the class can represent even totals.
The second progression then isolates a prime summand above any cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace Goldbach18.Seed56
variable {d T : ℕ}

theorem seed_residue (hd : 0<d) (par : d%2=0 → T%2=0) :
    ∃ x : ℕ, x.Coprime d ∧ ∀ p : ℕ, p.Prime → p ∣ d → ¬(x ≡ T [MOD p]) := by
  let f (p : ℕ) := if T%p=1 then 2 else 1
  obtain ⟨x,h⟩ := Nat.chineseRemainderOfFinset f id d.primeFactors
    (fun _ a => (Nat.mem_primeFactors.mp a).1.ne_zero)
    (fun _ a _ b e =>
      (Nat.coprime_primes (Nat.mem_primeFactors.mp a).1
        (Nat.mem_primeFactors.mp b).1).mpr e)
  have good (p : ℕ) (pr : p.Prime) (pd : p ∣ d) : 0<x%p ∧ x%p≠T%p := by
    have lo := pr.two_le
    have two : p=2 → T%p=0 := by
      intro e
      subst p
      exact par (Nat.mod_eq_zero_of_dvd pd)
    have high : f p<p := by unfold f; split <;> omega
    have eq : x%p=f p%p := h p (Nat.mem_primeFactors.mpr ⟨pr,pd,hd.ne'⟩)
    rw [eq,Nat.mod_eq_of_lt high]
    unfold f
    split <;> omega
  refine ⟨x,Nat.coprime_of_dvd ?_,fun p pr dv => (good p pr dv).2⟩
  intro p pr px pd
  exact (good p pr pd).1.ne' (Nat.mod_eq_zero_of_dvd px)

theorem launch_parity (hd : 0<d) (par : d%2=0 → T%2=0) (B : ℕ) :
    ∃ r : ℕ, B<r ∧ r.Prime ∧ (T+d*(r+1)-r).Coprime d := by
  obtain ⟨x,c,avoid⟩ := seed_residue hd par
  obtain ⟨r,lo,pr,eq⟩ := Nat.forall_exists_prime_gt_and_modEq B hd.ne' c
  refine ⟨r,lo,pr,Nat.coprime_of_dvd ?_⟩
  intro p hp m pd
  have hi : r≤T+d*(r+1) := by have := Nat.le_mul_of_pos_left (r+1) hd;omega
  have u : r ≡ T+d*(r+1) [MOD p] := (Nat.modEq_iff_dvd' hi).mpr m
  have t : T+d*(r+1) ≡ T [MOD p] := by
    simpa only [Nat.add_zero] using (dvd_mul_of_dvd_left pd (r+1)).modEq_zero_nat.add_left T
  exact avoid p hp pd ((eq.of_dvd pd).symm.trans (u.trans t))

theorem launch (hd : 0<d) (ed : d%2=0) (et : T%2=0) (B : ℕ) :
    ∃ r : ℕ, B<r ∧ r.Prime ∧ (T+d*(r+1)-r).Coprime d :=
  launch_parity hd (fun _ => (show d%2=T%2 from ed.trans et.symm).symm.trans ed) B

theorem launch_pair_parity (hd : 0<d) (par : d%2=0 → T%2=0) (B : ℕ) :
    ∃ j : ℕ, B<j ∧ (∃ r : ℕ, B<r ∧ r.Prime ∧ (T+d*j-r).Prime ∧ r+B<T+d*j) ∧
      ∀ i : ℕ, i < B → ¬(T+d*j-i).Prime := by
  let T' := T+d*(B+1)
  have even : d%2=0 → T'%2=0 := by
    intro e
    unfold T'
    rw [Nat.add_mod,Nat.mul_mod,e,par e]
    simp
  obtain ⟨r,lo,pr,cp⟩ := launch_parity hd even B
  obtain ⟨l,big,other⟩ := progression hd cp r
  let j := B+1+(r+1)+l
  have H : T+d*j = r+(T'+d*(r+1)-r+d*l) := by
    have := Nat.le_mul_of_pos_left (r+1) hd
    unfold T' j
    rw [Nat.mul_add,Nat.mul_add]
    omega
  refine ⟨j,by unfold j;omega,⟨r,lo,pr,?_,?_⟩,?_⟩
  · rwa [show T+d*j-r=T'+d*(r+1)-r+d*l by omega]
  · have := Nat.le_mul_of_pos_left (r+1) hd
    have := Nat.le_mul_of_pos_left (B+1) hd
    unfold T' at H
    omega
  intro i le
  rw [H]
  exact other i (by omega)

theorem launch_pair (hd : 0<d) (ed : d%2=0) (et : T%2=0) (B : ℕ) :
    ∃ j : ℕ, B<j ∧ (∃ r : ℕ, B<r ∧ r.Prime ∧ (T+d*j-r).Prime ∧ r+B<T+d*j) ∧
      ∀ i : ℕ, i < B → ¬(T+d*j-i).Prime :=
  launch_pair_parity hd (fun _ => (show d%2=T%2 from ed.trans et.symm).symm.trans ed) B

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.seed_residue
#print axioms Goldbach18.Seed56.launch
#print axioms Goldbach18.Seed56.launch_pair
#print axioms Goldbach18.Seed56.launch_pair_parity
