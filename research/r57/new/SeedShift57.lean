import SeedRow57
/-! Shift a whole interval into the middle of a large even total.  Every
tested coordinate is composite and both retain the least factor of the
offset.  This gives arbitrarily many simultaneous surcharges which do
not come from primality of either coordinate. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace Goldbach18.Seed57
open Seed54 Seed55 Seed56 Rise56 Cross49 Finset
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n d u v : ℕ}
  {x y : A k} {L : Logs k} {i j : ℤ} {c : Zone}

variable {T X Y C r : ℕ}

theorem preserve (big : 2*Y < T) (cov : covers Y T) (lo : 2 ≤ r) (hi : r ≤ Y)
    (x : ℕ) (eq : x=T+r ∨ x=T-r) :
    x.minFac=r.minFac ∧ ¬x.Prime := by
  have pr := Nat.minFac_prime (show r ≠ 1 by omega)
  have le := Nat.le_of_dvd (by omega : 0 < r) (Nat.minFac_dvd r)
  have dv := cov _ (le.trans hi) pr
  have dv' : r.minFac ∣ x := by
    rcases eq with e|e <;> rw [e]
    · exact dvd_add dv (Nat.minFac_dvd r)
    exact Nat.dvd_sub dv (Nat.minFac_dvd r)
  have small := Nat.minFac_le_of_dvd pr.two_le dv'
  have pr' := Nat.minFac_prime (show x ≠ 1 by omega)
  have d := cov _ (small.trans (le.trans hi)) pr'
  have d' : x.minFac ∣ r := by
    rcases eq with e|e
    · exact (Nat.dvd_add_right d).mp (e ▸ Nat.minFac_dvd x)
    have s := Nat.dvd_sub d (Nat.minFac_dvd x)
    rwa [show T-x=r by omega] at s
  have lower := Nat.minFac_le_of_dvd pr'.two_le d'
  exact ⟨by omega,fun t => by have := t.minFac_eq;omega⟩

theorem priced (hk : 7 ≤ k) (big : 2*Y < T) (cov : covers Y T)
    (pr : r.Prime) (hi : r ≤ Y) (size : k^(4*C+10) ≤ r) :
    C*(2*T) ≤ Fee k (2*T) (T+r) := by
  have hr := pr.two_le
  have both (x : ℕ) (eq : x=T+r ∨ x=T-r) :
      C*(2*T)+(2*(T+r)+2) ≤ bound k x := by
    have e := (preserve big cov hr hi x eq).1.trans pr.minFac_eq
    have log := Nat.le_log_of_pow_le (show 2 ≤ k by omega) size
    have u := Nat.mul_le_mul_left x log
    have c := Nat.mul_le_mul_left C (show 2*T ≤ 4*x by omega)
    rw [show x*(4*C+10)=C*(4*x)+10*x by ring] at u
    rw [bound,e,ite_eq_left (by omega)]
    omega
  have l := both (T+r) (.inl rfl)
  have t := both (T-r) (.inr rfl)
  have np := (preserve big cov hr hi (T+r) (.inl rfl)).2
  rw [Fee,ite_eq_right np,show 2*T-(T+r)=T-r by omega]
  omega

def AllComposite (T X Y : ℕ) : Prop :=
  ∀ r, X < r → r ≤ Y → ¬(T+r).Prime ∧ ¬(T-r).Prime

lemma AllComposite.clear (c : AllComposite T X Y) :
    Clear (T+Y) (T-Y) (T+X) := by
  intro i l u hit
  have t := (c (i-T) (by omega) (by omega)).1
  rw [show T+(i-T)=i by omega] at t
  exact t hit.1

theorem shifted (v : Valid M o z) (hk : 7 ≤ k)
    (lx : 1 ≤ X) (xy : X ≤ Y) (big : 2*Y < T) (cov : covers Y T)
    (size : k^(4*C+10) ≤ X) :
    AllComposite T X Y ∧
    ∃ n, run M (pair o (T+Y) (T-Y)) n=some (pair o (T+X) (T-X)) ∧
      charge (T+Y) (T-Y) + (primes X Y).card*(C*(2*T)) ≤ charge (T+X) (T-X) + n := by
  have c : AllComposite T X Y := by
    intro r l h
    have lo : 2 ≤ r := by omega
    exact ⟨(preserve big cov lo h _ (.inl rfl)).2,(preserve big cov lo h _ (.inr rfl)).2⟩
  obtain ⟨n,g,cost⟩ := accumulate (b:=T-X) v hk (by omega) (by omega)
    (by omega) (by omega) c.clear
  rw [show T+Y+(T-Y)=2*T by omega] at cost
  refine ⟨c,n,g,le_trans (Nat.add_le_add_left ?_ _) cost⟩
  let S := (primes X Y).image (fun r => T+r)
  have inj : Function.Injective (fun r : ℕ => T+r) := fun _ _ e => Nat.add_left_cancel e
  have sub : S ⊆ Ioc (T+X) (T+Y) := by
    intro i hi
    obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
    obtain ⟨l,h⟩ := mem_Ioc.mp (mem_filter.mp hr).1
    exact mem_Ioc.mpr ⟨by omega,by omega⟩
  calc
    _ = ∑ _i ∈ S, C*(2*T) := by simp [S,card_image_of_injective _ inj]
    _ ≤ ∑ i ∈ S, Fee k (2*T) i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨r,hr,rfl⟩ := mem_image.mp hi
      obtain ⟨m,pr⟩ := mem_filter.mp hr
      obtain ⟨l,h⟩ := mem_Ioc.mp m
      exact priced hk big cov pr h (size.trans l.le)
    _ ≤ _ := sum_le_sum_of_subset sub

theorem many_composites (v : Valid M o z) (hk : 7 ≤ k) (C J B : ℕ) :
    ∃ X Y T n, 1 ≤ X ∧ X ≤ Y ∧ 2*Y < T ∧ B < T ∧ J ≤ (primes X Y).card ∧
      AllComposite T X Y ∧
      run M (pair o (T+Y) (T-Y)) n=some (pair o (T+X) (T-X)) ∧
      charge (T+Y) (T-Y) + (primes X Y).card*(C*(2*T)) ≤ charge (T+X) (T-X) + n := by
  let X := k^(4*C+10)
  have lx : 1 ≤ X := Nat.pow_pos (by omega)
  obtain ⟨Y,xy,count⟩ := many X J
  let T := (2*Y+B+1).factorial
  have pos : 2*Y+B+1 ≤ T := Nat.self_le_factorial _
  have cov : covers Y T := fun _ h pr => Nat.dvd_factorial pr.pos (by omega)
  obtain ⟨c,n,g,price⟩ := shifted (C:=C) v hk lx xy (by omega : 2*Y < T) cov le_rfl
  exact ⟨X,Y,T,n,lx,xy,by omega,by omega,count,c,g,price⟩

end Goldbach18.Seed57
#print axioms Goldbach18.Seed57.preserve
#print axioms Goldbach18.Seed57.shifted
#print axioms Goldbach18.Seed57.many_composites

