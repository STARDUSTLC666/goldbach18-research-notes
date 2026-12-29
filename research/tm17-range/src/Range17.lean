import NextMerge
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
/-! Descending trial division on the unchanged Next17.  A trial starts at
divisor d, with the inner separator at distance d+1 to the left of the
right boundary.  Well-formed inputs allow 1 ≤ d < n. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Next.Range
open Split (mark testTime trialCost)
variable {n d a k : ℕ}

def input (n d : ℕ) (l r : Bits) := trial (d-1) (n-d-1) l r
def time (n d : ℕ) := trialCost (d-1) (n-d-1)

structure Legal (n d : ℕ) : Prop where
  pos : 1 ≤ d
  small : d < n

structure Safe (n d : ℕ) : Prop extends Legal n d where
  enough : ¬n.Prime → n.minFac ≤ d

structure Hit (n d a : ℕ) : Prop where
  dvd : a+1 ∣ n
  le : a < d
  top : ∀ b, a+1 < b → b ≤ d → ¬b ∣ n

theorem Legal.two (v : Legal n d) : 2 ≤ n := by
  have := v.pos
  have := v.small
  omega

theorem Hit.unique {b : ℕ} (u : Hit n d a) (v : Hit n d b) : a=b := by
  have := u.le
  have := v.le
  rcases lt_trichotomy a b with h|h|h
  · exact (u.top _ (by omega) (by omega) v.dvd).elim
  · exact h
  · exact (v.top _ (by omega) (by omega) u.dvd).elim

theorem verify (v : Legal n d) :
    ∃ a, Hit n d a ∧ ∀ l r, Go machine (time n d) (input n d l r) (gate n a l r) := by
  have hd := v.pos
  have hi := v.small
  have w (l r : Bits) : ∃ a, Hit n d a ∧ Go machine (time n d) (input n d l r) (gate n a l r) := by
    obtain ⟨a,⟨dv,bd,t⟩,g⟩ := bounded (d-1) (n-d-1) n (by omega) l r
    exact ⟨a,⟨dv,by omega,fun b x y => t b x (by omega)⟩,g⟩
  obtain ⟨a,h,_⟩ := w [] []
  refine ⟨a,h,fun l r => ?_⟩
  obtain ⟨b,u,g⟩ := w l r
  rwa [h.unique u]

/-- Exact comparator for the prime branch, including under-tested composites. -/
theorem Hit.zero (h : Hit n d a) (v : Legal n d) : a=0 ↔ d < n.minFac := by
  have hn := v.two
  have hd := h.le
  constructor
  · intro eq
    have mp := (Nat.minFac_prime (show n≠1 by omega)).two_le
    by_contra! f
    exact h.top n.minFac (by omega) f n.minFac_dvd
  · intro f
    by_contra ne
    have := Nat.minFac_le_of_dvd (by omega : 2≤a+1) h.dvd
    omega

theorem Hit.exact_iff (h : Hit n d a) (v : Legal n d) :
    (a=0 ↔ n.Prime) ↔ Safe n d := by
  rw [h.zero v]
  constructor
  · intro ok
    exact ⟨v,fun bad => le_of_not_gt (fun f => bad (ok.mp f))⟩
  · intro cap
    constructor
    · intro lt
      by_contra bad
      exact (not_le_of_gt lt) (cap.enough bad)
    · intro pr
      rw [pr.minFac_eq]
      exact v.small

/-- Equality with the unrestricted gate requires a separate, stronger test. -/
theorem Hit.full_iff (h : Hit n d a) (v : Legal n d) :
    a=mark n ↔ n / n.minFac ≤ d := by
  have old := (test v.two [] []).1
  rw [←old.size]
  constructor
  · intro eq
    have := h.le
    omega
  · intro le
    exact h.unique ⟨old.divisor,by omega,fun b x y => old.maximal b x (lt_of_le_of_lt y v.small)⟩

theorem window (v : Safe n d) :
    ∃ a, Hit n d a ∧ (a=0 ↔ n.Prime) ∧
        ∀ l r, Go machine (time n d) (input n d l r) (gate n a l r) := by
  obtain ⟨a,h,g⟩ := verify v.toLegal
  exact ⟨a,h,(h.exact_iff v.toLegal).mpr v,g⟩

theorem covers (v : Legal n d) (h : n.sqrt ≤ d) : Safe n d := by
  refine ⟨v,fun bad => le_trans (Nat.le_sqrt.mpr ?_) h⟩
  rw [←sq]
  exact Nat.minFac_sq_le_self (by have := v.two;omega) bad

theorem square (hn : 2 ≤ n) : Safe n n.sqrt :=
  covers ⟨Nat.sqrt_pos.mpr (by omega),Nat.sqrt_lt_self hn⟩ (by rfl)

theorem full (hn : 2 ≤ n) : Safe n (n-1) :=
  covers ⟨by omega,by omega⟩ (by have := Nat.sqrt_lt_self hn;omega)

def offset (n k : ℕ) := max 1 (n-k)

theorem offset_legal (hn : 2≤n) (hk : 1≤k) : Legal n (offset n k) := by
  unfold offset
  exact ⟨by omega,by omega⟩

theorem offset_prime (p : n.Prime) (hk : 1≤k) : Safe n (offset n k) :=
  ⟨offset_legal p.two_le hk,fun f => (f p).elim⟩

theorem offset_safe (hn : 5≤n) (hk : 1≤k) (size : 2*k≤n+2) : Safe n (offset n k) := by
  apply covers (offset_legal (by omega) hk)
  suffices n.sqrt < n-k+1 by unfold offset;omega
  apply Nat.sqrt_lt.mpr
  have big : 3≤n-k+1 := by omega
  have linear : n≤2*(n-k+1) := by omega
  nlinarith

theorem offset_two (hn : 2≤n) : Safe n (offset n 2) := by
  by_cases h : 5≤n
  · exact offset_safe h (by decide) (by omega)
  rcases (show n=2 ∨ n=3 ∨ n=4 by omega) with rfl|rfl|rfl
  · exact offset_prime Nat.prime_two (by decide)
  · exact offset_prime Nat.prime_three (by decide)
  · exact covers (offset_legal (by decide) (by decide)) (by decide +kernel)

theorem offset_three (hn : 2≤n) : Safe n (offset n 3) ↔ n≠4 := by
  constructor
  · intro v eq
    subst n
    have bad := v.enough (by decide +kernel)
    exact (by decide +kernel : ¬Nat.minFac 4 ≤ offset 4 3) bad
  · intro ne
    by_cases h : 5≤n
    · exact offset_safe h (by decide) (by omega)
    rcases (show n=2 ∨ n=3 by omega) with rfl|rfl
    · exact offset_prime Nat.prime_two (by decide)
    · exact offset_prime Nat.prime_three (by decide)

/-- Exact false positive at 4 if the first divisor is set to max(1,n−3). -/
theorem four (l r : Bits) : Go machine (time 4 (offset 4 3))
    (input 4 (offset 4 3) l r) (gate 4 0 l r) ∧ ¬Nat.Prime 4 := by
  obtain ⟨a,h,g⟩ := verify (offset_legal (n:=4) (k:=3) (by decide) (by decide))
  have eq := (h.zero (offset_legal (by decide) (by decide))).mpr (by decide +kernel)
  subst a
  exact ⟨g l r,by decide +kernel⟩

end TM17.Next.Range
#print axioms TM17.Next.Range.window
#print axioms TM17.Next.Range.Hit.full_iff
#print axioms TM17.Next.Range.offset_safe
#print axioms TM17.Next.Range.offset_two
#print axioms TM17.Next.Range.offset_three
#print axioms TM17.Next.Range.four
