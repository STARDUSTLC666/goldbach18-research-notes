import SeedCuts56
/-! Two prime progressions isolate any skipped prime index. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace Goldbach18.Seed56
open Cross49 Seed54 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b d r : ℕ}

/-- First choose a representative u large and prime in the given class.
Then force w+r−i to have u+r−i as a proper divisor for every i<r. -/
theorem progression {x : ℕ} (hd : 0<d) (cp : x.Coprime d) (r : ℕ) :
    ∃ j : ℕ, (x+d*j).Prime ∧ ∀ i, i < r → ¬(r+(x+d*j)-i).Prime := by
  obtain ⟨u,hu,pu,cu⟩ := Nat.forall_exists_prime_gt_and_modEq (d+r+x) hd.ne' cp
  let P := ∏ i ∈ range r, (r-i+u)
  have pos : 0<P := prod_pos fun i _ => by omega
  have c : u.Coprime (d*P) := by
    apply Nat.Coprime.mul_right
    · exact pu.coprime_iff_not_dvd.mpr (fun e => by have := Nat.le_of_dvd hd e; omega)
    apply Nat.coprime_prod_right_iff.mpr
    intro i hi
    have := mem_range.mp hi
    exact Nat.coprime_add_self_right.mpr (pu.coprime_iff_not_dvd.mpr
      (fun e => by have := Nat.le_of_dvd (by omega : 0<r-i) e;omega))
  obtain ⟨w,hw,pw,cw⟩ := Nat.forall_exists_prime_gt_and_modEq u
    (Nat.mul_pos hd pos).ne' c
  have e : d*P ∣ w-u := (Nat.modEq_iff_dvd' hw.le).mp cw.symm
  have du : d ∣ u-x := (Nat.modEq_iff_dvd' (show x≤u by omega)).mp cu.symm
  have dw : d ∣ w-x := by
    rw [show w-x=w-u+(u-x) by omega]
    exact dvd_add ((dvd_mul_right d P).trans e) du
  obtain ⟨j,eq⟩ := dw
  refine ⟨j,?_⟩
  rw [show x+d*j=w by omega]
  refine ⟨pw,?_⟩
  intro i hi bad
  have di : r-i+u ∣ P := dvd_prod_of_mem _ (mem_range.mpr hi)
  have div : r-i+u ∣ r+w-i := by
    rw [show r+w-i=(r-i+u)+(w-u) by omega]
    exact dvd_add (dvd_refl _) (di.trans ((dvd_mul_left P d).trans e))
  rcases (Nat.dvd_prime bad).mp div with e|e <;> omega

theorem Family.common (h : Family M o p q a b d) (v : Valid M o z)
    (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) (sum : p+q=a+b)
    (hd : 0<d) (lo : a<r) (hi : r≤p) (pr : r.Prime) :
    ¬(p+q-r).Coprime d := by
  intro cop
  obtain ⟨j,H,B⟩ := progression hd cop r
  have quiet : Quiet a (b+d*j) := by
    intro i le _
    rw [show a+(b+d*j)=r+(p+q-r+d*j) by omega]
    exact B i (by omega)
  obtain ⟨n,g⟩ := h j
  obtain ⟨m,u⟩ := terminal v quiet ha (by omega)
  have full : run M (pair o p (q+d*j)) (n+m)=some (output z (p+(q+d*j))) := by
    rw [run_add,g,show p+(q+d*j)=a+(b+d*j) by omega]
    exact u
  exact must_quiet v hp (by omega) full r hi pr
    (by rwa [show p+(q+d*j)-r=p+q-r+d*j by omega])

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.progression
#print axioms Goldbach18.Seed56.Family.common
