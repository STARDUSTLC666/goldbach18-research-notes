import SeedChain56
/-! A single prescribed finite descent can incur an arbitrarily large
multiple of the total at every prime index in an arbitrarily long block.
Divisibility by the small primes realizes all the desired least factors
simultaneously, without a conjecture on prime distribution. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace Goldbach18.Seed56
open Cross49 Seed54 Finset
variable {k N i p a C : ℕ} {M : Machine k} {o z : Fin k}

def primes (a p : ℕ) := (Ioc a p).filter Nat.Prime
def covers (p N : ℕ) := ∀ r : ℕ, r≤p → r.Prime → r ∣ N

theorem least (high : 2*p<N) (h : covers p N) (pr : i.Prime) (le : i≤p) :
    (N-i).minFac=i ∧ ¬(N-i).Prime := by
  have hi := pr.two_le
  have dv : i ∣ N-i := Nat.dvd_sub (h i le pr) (dvd_refl _)
  have small := Nat.minFac_le_of_dvd hi dv
  have P := Nat.minFac_prime (show N-i ≠ 1 by omega)
  have dv' : (N-i).minFac ∣ i := by
    have t := Nat.dvd_sub (h _ (small.trans le) P) (Nat.minFac_dvd (N-i))
    rwa [show N-(N-i)=i by omega] at t
  have eq := (Nat.dvd_prime pr).mp dv'
  have e : (N-i).minFac=i := eq.resolve_left P.ne_one
  exact ⟨e,fun t => by have := t.minFac_eq;omega⟩

theorem multiple_quiet (high : 2*p<N) (h : covers p N) :
    Quiet p (N-p) := by
  intro i le pr
  rw [show p+(N-p)=N by omega]
  exact (least high h pr le).2

theorem bonus (hk : 2≤k) (high : 2*p<N) (h : covers p N)
    (large : k^(2*C+12) ≤ i) (le : i≤p) (pr : i.Prime) :
    C*N ≤ extra k N i := by
  have eq := (least high h pr le).1
  have log := Nat.le_log_of_pow_le hk large
  have e := Nat.mul_le_mul_left (N-i) log
  have c := Nat.mul_le_mul_left C (show N≤2*(N-i) by omega)
  have hi := pr.two_le
  simp only [extra,ite_eq_left pr,eq]
  rw [Nat.mul_add,Nat.mul_comm (N-i) (2*C),mul_assoc,mul_left_comm] at e
  split <;> omega

theorem batch (v : Valid M o z) (ha : 1≤a) (le : a≤p) (high : 2*p<N)
    (h : covers p N) (size : k^(2*C+12) ≤ a) :
    ∃ n, run M (pair o p (N-p)) n=some (pair o a (N-a)) ∧
      charge p (N-p)+(primes a p).card*(C*N) ≤ charge a (N-a)+n := by
  obtain ⟨n,g,price⟩ := add_cost (p:=p) (q:=N-p) (b:=N-a) v ha (by omega) le
    (by omega) (multiple_quiet high h)
  rw [show p+(N-p)=N by omega] at price
  refine ⟨n,g,le_trans (Nat.add_le_add_left ?_ _) price⟩
  calc
    _ = ∑ _i ∈ primes a p, C*N := by simp
    _ ≤ ∑ i ∈ primes a p, extra k N i := by
      apply sum_le_sum
      intro i hi
      obtain ⟨m,pr⟩ := mem_filter.mp hi
      obtain ⟨l,r⟩ := mem_Ioc.mp m
      exact bonus (alphabet v) high h (size.trans l.le) r pr
    _ ≤ _ := sum_le_sum_of_subset (filter_subset _ _)

theorem many (a J : ℕ) : ∃ p, a≤p ∧ J≤(primes a p).card := by
  induction J with
  | zero => exact ⟨a,le_rfl,Nat.zero_le _⟩
  | succ J ih =>
    obtain ⟨p,pa,c⟩ := ih
    obtain ⟨u,pu,pr⟩ := Nat.exists_infinite_primes (p+1)
    have m : insert u (primes a p) ⊆ primes a u := by
      intro i hi
      rcases mem_insert.mp hi with rfl|e
      · exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨by omega,le_rfl⟩,pr⟩
      obtain ⟨l,P⟩ := mem_filter.mp e
      obtain ⟨l,r⟩ := mem_Ioc.mp l
      exact mem_filter.mpr ⟨mem_Ioc.mpr ⟨l,by omega⟩,P⟩
    have h := card_le_card m
    rw [card_insert_of_notMem (by simp [primes,show ¬u≤p by omega])] at h
    exact ⟨u,by omega,by omega⟩

theorem repeated (v : Valid M o z) (C J B : ℕ) :
    ∃ a p N n, 1≤a ∧ a≤p ∧ 2*p<N ∧ B<N ∧ J≤(primes a p).card ∧
      Quiet p (N-p) ∧ run M (pair o p (N-p)) n=some (pair o a (N-a)) ∧
      charge p (N-p)+(primes a p).card*(C*N) ≤ charge a (N-a)+n := by
  let a := k^(2*C+12)
  have ha : 1≤a := Nat.pow_pos (by have := alphabet v;omega)
  obtain ⟨p,ap,count⟩ := many a J
  let N := (2*p+B+1).factorial
  have pos : 2*p+B+1≤N := Nat.self_le_factorial _
  have h : covers p N := fun i hi pr => Nat.dvd_factorial pr.pos (by omega)
  obtain ⟨n,g,c⟩ := batch (C:=C) v ha ap (by omega : 2*p<N) h le_rfl
  exact ⟨a,p,N,n,ha,ap,by omega,by omega,count,multiple_quiet (by omega) h,g,c⟩

end Goldbach18.Seed56
#print axioms Goldbach18.Seed56.least
#print axioms Goldbach18.Seed56.batch
#print axioms Goldbach18.Seed56.repeated
