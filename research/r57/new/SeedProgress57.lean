import SeedLaunch56
/-! For every fixed positive even difference and every threshold,
construct an infinite arithmetic progression of coprime composite
pairs, both coordinates free of small prime factors. -/
set_option autoImplicit false
set_option maxHeartbeats 1900000
namespace Goldbach18.Seed57
open Seed56
variable {x y W K d u : ℕ}

lemma initial_pair (hw : 0 < W) (hd : d%2=0) :
    ∃ x, d+3 ≤ x ∧ x.Coprime W ∧ (x+d).Coprime W := by
  obtain ⟨r,c,avoid⟩ := seed_residue hw (T:=d) (fun _ => hd)
  let j := 2*d+3
  let a := r+W*j
  have e : 2*d+3 ≤ W*j := Nat.le_mul_of_pos_left _ hw
  have hi : 2*d+3 ≤ a := by unfold a; omega
  refine ⟨a-d,by omega,?_,?_⟩
  · apply Nat.coprime_of_dvd
    intro p pr dv pw
    have m : d ≡ a [MOD p] := (Nat.modEq_iff_dvd' (show d ≤ a by omega)).mpr dv
    have z : a ≡ r [MOD p] := by
      simpa only [a,Nat.add_zero] using (dvd_mul_of_dvd_left pw j).modEq_zero_nat.add_left r
    exact avoid _ pr pw (m.trans z).symm
  rw [show a-d+d=a by omega]
  exact (Nat.coprime_add_mul_left_left _ _ _).mpr c

lemma grow (hx : 2 ≤ x) (cx : x.Coprime W) (hu : 0 < u)
    (dv : W ∣ u) (dx : x ∣ u) (t : ℕ) :
    ¬(x+u*(t+1)).Prime ∧ (x+u*(t+1)).Coprime W := by
  constructor
  · intro p
    have h := dvd_add (dvd_refl x) (dvd_mul_of_dvd_left dx (t+1))
    have pos : 0 < u*(t+1) := Nat.mul_pos hu (by omega)
    rcases (Nat.dvd_prime p).mp h with e|e
    · omega
    exact (Nat.lt_add_of_pos_right pos).ne e
  obtain ⟨s,f⟩ := dv
  rw [f,Nat.mul_assoc]
  exact (Nat.coprime_add_mul_left_left _ _ _).mpr cx

lemma rough (hx : 2 ≤ x) (cx : x.Coprime K.factorial) : K < x.minFac := by
  by_contra! small
  have pr := Nat.minFac_prime (show x ≠ 1 by omega)
  have h := cx.of_dvd_left (Nat.minFac_dvd x)
  exact pr.coprime_iff_not_dvd.mp h (Nat.dvd_factorial pr.pos small)

def Neighbors (K d p : ℕ) := d+3 ≤ p ∧ K < p.minFac ∧ K < (p+d).minFac ∧
    p.Coprime (p+d) ∧ ¬p.Prime ∧ ¬(p+d).Prime

theorem neighbors (K : ℕ) (hd : 0 < d) (even : d%2=0) :
    ∃ x u, 0 < u ∧ ∀ t : ℕ, Neighbors K d (x+u*t) := by
  let W := (K+d).factorial
  have pos : 0 < W := Nat.factorial_pos _
  have dvd : d ∣ W := Nat.dvd_factorial hd (by omega)
  obtain ⟨x,hx,cx,cy⟩ := initial_pair pos even
  let u := W*(x*(x+d))
  have hu : 0 < u := Nat.mul_pos pos (Nat.mul_pos (by omega) (by omega))
  have dv : W ∣ u := dvd_mul_right _ _
  have dx : x ∣ u := dvd_mul_of_dvd_right (dvd_mul_right _ _) _
  have dy : x+d ∣ u := dvd_mul_of_dvd_right (dvd_mul_left _ _) _
  refine ⟨x+u,u,hu,?_⟩
  intro t
  have eq : x+u+u*t=x+u*(t+1) := by rw [Nat.mul_succ];omega
  have eq' : x+u*(t+1)+d=x+d+u*(t+1) := by omega
  obtain ⟨np,cp⟩ := grow (by omega) cx hu dv dx t
  obtain ⟨nq,cq⟩ := grow (by omega) cy hu dv dy t
  have lp := rough (K:=K+d) (by omega) cp
  have lq := rough (K:=K+d) (by omega) cq
  rw [←eq'] at nq lq
  rw [eq]
  exact ⟨by omega,by omega,by omega,Nat.coprime_self_add_right.mpr
    (cp.of_dvd_right dvd),np,nq⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.initial_pair
#print axioms Goldbach18.Seed57.neighbors

