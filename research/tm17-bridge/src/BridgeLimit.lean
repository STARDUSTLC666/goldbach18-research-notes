import BridgeRay
import Mathlib.NumberTheory.LSeries.PrimesInAP
/-! A short re-entry at any single size can be transported to arbitrarily
large genuine prime-pair exits. This forces a false positive in the next row. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace TM17.Bridge
open Split (trialCost testTime)

theorem roughNeighbor (bound limit : ℕ) :
    ∃ p, limit < p ∧ 3 ≤ p ∧ bound < p ∧ p.Prime ∧ ¬(p+2).Prime ∧
      ∀ d, 2 ≤ d → d ≤ bound → ¬d ∣ p+2 := by
  let m := 4*bound.factorial
  have pos := Nat.factorial_pos bound
  have ge : 4 ≤ m := by unfold m;omega
  have odd : Odd (m-1) := ⟨2*bound.factorial-1,by unfold m;omega⟩
  have good : (m+1).Coprime (m*(m-1)) := by
    rw [Nat.coprime_mul_iff_right]
    constructor
    · rw [Nat.coprime_self_add_left]
      exact Nat.coprime_one_left m
    · rw [show m+1=(m-1)+2 by omega,Nat.coprime_self_add_left]
      exact Nat.coprime_two_left.mpr odd
  let modulus := m*(m-1)
  have size : m+1 ≤ modulus := by
    have := Nat.mul_le_mul_left m (by omega : 2 ≤ m-1)
    unfold modulus
    omega
  have cop := (Nat.coprime_self_sub_left size).mpr good
  obtain ⟨p,gt,hp,hmod⟩ := Nat.forall_exists_prime_gt_and_modEq
    (modulus+bound+limit+4) (by omega : modulus ≠ 0) cop
  have dd := (Nat.modEq_iff_dvd' (by omega)).mp hmod.symm
  have joint : modulus ∣ p+(m+1) := by
    rw [show p+(m+1)=p-(modulus-(m+1))+modulus by omega]
    exact Nat.dvd_add dd (dvd_refl _)
  have dm := dvd_trans (dvd_mul_right m (m-1)) joint
  have dn := dvd_trans (dvd_mul_left (m-1) m) joint
  have base : m ∣ p+1 := by
    rw [show p+1=p+(m+1)-m by omega]
    exact Nat.dvd_sub dm (dvd_refl _)
  have factor : m-1 ∣ p+2 := by
    rw [show p+2=p+(m+1)-(m-1) by omega]
    exact Nat.dvd_sub dn (dvd_refl _)
  refine ⟨p,by omega,by omega,by omega,hp,?_,?_⟩
  · intro yes
    exact (Nat.prime_def_lt'.mp yes).2 (m-1) (by omega) (by omega) factor
  · intro d lo hi bad
    have sm : d ∣ p+1 := dvd_trans (dvd_trans (Nat.dvd_factorial (by omega) hi)
      (dvd_mul_left bound.factorial 4)) base
    have one := Nat.dvd_sub bad sm
    rw [show p+2-(p+1)=1 by omega,Nat.dvd_one] at one
    omega

variable (o : Slots) {p d t : ℕ}

def signal (p : ℕ) := view (accepted p 3 [] [])

theorem blind (lo : 1 ≤ d) (hi : d ≤ p+1)
    (rough : ∀ i, 2 ≤ i → i ≤ d → ¬ i ∣ p+2) :
    ∃ t, run (table o) (view (retryOdd p d)) t=some (signal (p+2)) := by
  obtain ⟨a,⟨dvd,le,_⟩,g⟩ := bounded o (d-1) (p+1-d) (p+2) (by omega) []
    (zero 4 [true,true])
  have eq : a=0 := by
    by_contra ne
    exact rough _ (by omega) (by omega) dvd
  rw [eq] at g
  have path := g.plus (rightEntry o (p+2) (q:=3) (by decide) [] [])
  obtain ⟨m,z⟩ := test o (n:=3) (by decide) (zero (p+2+1) [true]) [true]
  rw [m.zero.mpr (by decide)] at z
  exact ⟨_,iterate_sound (path.plus z)⟩

def startPair (p : ℕ) := view (pair p 3 [] [false,false])

theorem firstGate (hp : p.Prime) (ge : 3 ≤ p) :
    ∃ t, run (table o) (startPair p) t=some (view (launch p)) := by
  have odd := hp.eq_two_or_odd
  obtain ⟨a,pos,le,_,_,g⟩ := nextComposite o hp (q:=3) (by decide) (by decide)
    (by omega) [] []
  rw [show a=1 by omega] at g
  exact ⟨_,iterate_sound g⟩

/-- This is a semantic requirement on the candidate-search protocol.
It is stronger than the official blank-tape goal. -/
def SoundNext : Prop :=
  ∀ p, 3 ≤ p → p.Prime → ¬(p+2).Prime → ∀ t,
    run (table o) (startPair p) t ≠ some (signal (p+2))

/-- A single short return, even at an isolated input, implies arbitrarily
large prime-pair starts giving a spurious next-row acceptance. -/
theorem falseSignals (lo : 1 ≤ d) (hi : d ≤ p+1)
    (h : run (table o) (view (launch p)) t=some (view (retryOdd p d)))
    (short : t < 2*p+8) (limit : ℕ) :
    ∃ r, limit < r ∧ 3 ≤ r ∧ r.Prime ∧ ¬(r+2).Prime ∧
      (∀ i, 2 ≤ i → i ≤ d → ¬i ∣ r+2) ∧
      ∃ t, run (table o) (startPair r) t=some (signal (r+2)) := by
  obtain ⟨r,gt,ge,cap,prime,bad,rough⟩ := roughNeighbor d (p+limit)
  have extended := pump lo hi h short (r-p)
  rw [show p+(r-p)=r by omega] at extended
  obtain ⟨a,beginning⟩ := firstGate o prime ge
  obtain ⟨b,last⟩ := blind o lo (by omega) rough
  refine ⟨r,by omega,ge,prime,bad,rough,a+(t+b),?_⟩
  rw [run_add,beginning,Option.bind_some,run_add,extended,Option.bind_some,last]

theorem lowerBound (sound : SoundNext o) (lo : 1 ≤ d) (hi : d ≤ p+1)
    (h : run (table o) (view (launch p)) t=some (view (retryOdd p d))) :
    2*p+8 ≤ t := by
  by_contra! short
  obtain ⟨r,_,ge,hp,bad,_,s,eq⟩ := falseSignals o lo hi h short 0
  exact sound r ge hp bad s eq

end TM17.Bridge
#print axioms TM17.Bridge.roughNeighbor
#print axioms TM17.Bridge.blind
#print axioms TM17.Bridge.firstGate
#print axioms TM17.Bridge.falseSignals
#print axioms TM17.Bridge.lowerBound
