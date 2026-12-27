import Delay
import Dynamics
import Optimal
/-! Costs are multiplied by three. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace New18
variable {x y v : Conf} {u z k n p q a b : ℕ}

def Cost (x y : Conf) (u : ℕ) := ∃ t, run step x t = y ∧ u ≤ 3*t

theorem Cost.join (c : Cost x y u) (d : Cost y v z) : Cost x v (u+z) := by
  obtain ⟨i,e,l⟩ := c
  obtain ⟨j,f,m⟩ := d
  exact ⟨i+j,by rw [run_add,e,f],by omega⟩

theorem paid (h : Pos (pair p q) (pair a b)) (hk : 2*k ≤ p) :
    Cost (pair p q) (pair a b) (4*k^3) := by
  obtain ⟨t,lt,e⟩ := h
  exact ⟨t,e,delay hk lt (by rw [e];rfl)⟩

theorem paid_down (hp : 2 ≤ p) (hq : 2 ≤ q) (bad : ¬Represents (p+q)) (hk : 2*k ≤ p) :
    Cost (pair p q) (pair (p-1) (q+1)) (4*k^3) :=
  paid (ordinary_checked.1 p q hp hq (fun h => bad ⟨p,q,h.1,h.2,rfl⟩)) hk

theorem pass_cost (k : ℕ) (h : Represents (2*k+4)) :
    Cost (pair (2*k+2) 2) (pair (2*(k+1)+2) 2) (4*(k+1)^3 + 4*k^3) := by
  by_cases hz : k = 0
  · subst k
    exact paid (k:=1) (ordinary_checked.2 _ _ Nat.prime_two Nat.prime_two) le_rfl
  have comp : ¬ (2*k+2).Prime :=
    Nat.not_prime_of_dvd_of_lt (Nat.dvd_of_mod_eq_zero (by omega) : 2 ∣ 2*k+2)
      (by omega) (by omega)
  have down := paid (ordinary_checked.1 (2*k+2) 2 (by omega) (by omega)
    (fun f => comp f.1)) (by omega : 2*(k+1) ≤ 2*k+2)
  obtain ⟨p,q,pr,qr,e⟩ := h
  have pq := pr.two_le
  have qq := qr.two_le
  have three : 3 ≤ q := by
    by_contra small
    rw [show p=2*k+2 by omega] at pr
    exact comp pr
  have v := merge_from ordinary_checked pr qr (q-3) 3 (by omega) (by decide)
  rw [show p+(q-3)=2*k+2-1 by omega,show p+q=2*(k+1)+2 by omega] at v
  exact down.join (paid v (by omega : 2*k ≤ 2*k+2-1))

theorem climb (k : ℕ) (past : ∀ n, n<2*k+4 → n%2=0 → 4≤n → Represents n) :
    Cost blank (pair (2*k+2) 2) (78+2*k^4+2*k^2) := by
  induction k with
  | zero => exact ⟨26,boot,by decide⟩
  | succ k ih =>
    have a := ih (fun n le => past n (by omega))
    have b := pass_cost k (past _ (by omega) (by omega) (by omega))
    rw [show 78+2*(k+1)^4+2*(k+1)^2 =
      78+2*k^4+2*k^2+(4*(k+1)^3+4*k^3) by ring]
    exact a.join b

theorem collapse (k q : ℕ) (l : 2 ≤ q) (bad : ¬ Represents (2*k+2+q)) :
    Cost (pair (2*k+2) q) (pair 1 (2*k+1+q)) (4*(k+1)^3+2*k^2*(k+1)^2) := by
  induction k generalizing q with
  | zero =>
    rw [show 2*0+1+q=q+1 by omega]
    exact paid_down (k:=1) (by omega) l bad le_rfl
  | succ k ih =>
    have a := paid_down (by omega) l bad (by omega : 2*(k+2) ≤ 2*(k+1)+2)
    have b := paid_down (by omega) (by omega : 2≤q+1)
      (by rwa [show 2*(k+1)+2-1+(q+1)=2*(k+1)+2+q by omega] :
        ¬ Represents (2*(k+1)+2-1+(q+1))) (by omega : 2*(k+1) ≤ 2*(k+1)+2-1)
    have c := ih (q+1+1) (by omega)
      (by rwa [show 2*k+2+(q+1+1)=2*(k+1)+2+q by omega])
    rw [show 2*(k+1)+2-1-1=2*k+2 by omega] at b
    rw [show 2*k+1+(q+1+1)=2*(k+1)+1+q by omega] at c
    rw [show 4*(k+1+1)^3+2*(k+1)^2*(k+1+1)^2 =
      4*(k+2)^3 + (4*(k+1)^3 + (4*(k+1)^3+2*k^2*(k+1)^2)) by ring]
    exact a.join (b.join c)

def clock (k : ℕ) := 4*k^4+8*k^3+16*k^2+12*k+82
theorem alarm_time (k : ℕ) (h : FirstBad (2*k+4)) :
    Cost blank (pair 1 (2*k+3)) (clock k) := by
  have a := climb k h.2.2.2
  have b := collapse k 2 (by decide) h.2.2.1
  have e : clock k = 78+2*k^4+2*k^2+(4*(k+1)^3+2*k^2*(k+1)^2) := by unfold clock;ring
  rw [e]
  exact a.join b

theorem finiteGB (ev : n%2=0) (lo : 4≤n) (bound : n≤180000002) : Represents n := by
  obtain ⟨p,q,a,b,_,_,e⟩ := OddCert.range_even ev lo bound
  exact ⟨p,q,a,b,e⟩

theorem actual_equivalence : NoRepeat ↔ GB := from_blank ordinary_checked
end New18
#print axioms New18.actual_equivalence
#print axioms New18.alarm_time
