import LongBarrier
import Mathlib.Data.Nat.Factorial.Basic
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-! A block of consecutive composite right arguments forces every left
prime to create another stray 1. The terminal delimiter detects *every*
mistake, ruling out all lower pairs on the same line, at every time.
-/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Long
variable {p q i j : ℕ}

/-- Number of composite integers in [2,p]. -/
def growth : ℕ → ℕ
  | 0 => 0
  | 1 => 0
  | n+2 => if Nat.Prime (n+2) then growth (n+1) else growth (n+1)+1

/-- Every possible right argument up to the boundary is composite. -/
def blocked (p q : ℕ) : Prop := ∀ j : ℕ, q≤j → j<q+p → ¬j.Prime

theorem endOfBlockZ (hp : 1≤p) (hq : 2≤q) (block : blocked p q) (r : Bits) :
    ∃ t : ℕ, ∃ s : Bits, Go table t (pairZ p q [] r) (terminal (q+growth p) s) := by
  induction p generalizing q r with
  | zero => omega
  | succ n ih =>
    cases n with
    | zero => exact ⟨1,r,unitZ q r⟩
    | succ n =>
      by_cases prime : Nat.Prime (n+2)
      · have move := rightZ prime hq (block q (by omega) (by omega)) [] r
        have small : blocked (n+1) q := fun j lo hi => block j lo (by omega)
        obtain ⟨t,s,path⟩ := ih (by omega) hq small (true::r)
        rw [growth,ite_eq_left prime]
        exact ⟨_,s,move.plus path⟩
      · have move := leftPairZ (by omega) prime q [] r
        have small : blocked (n+1) (q+1) := fun j lo hi => block j (by omega) (by omega)
        obtain ⟨t,s,path⟩ := ih (by omega) (by omega) small r
        rw [growth,ite_eq_right prime,show q+(growth (n+1)+1)=q+1+growth (n+1) by omega]
        exact ⟨_,s,move.plus path⟩

theorem endOfBlock (hp : 1≤p) (hq : 2≤q) (block : blocked p q) :
    ∃ t : ℕ, ∃ s : Bits, run table (pair p q) t=some (view (terminal (q+growth p) s)) ∧
      step table (view (terminal (q+growth p) s))=none := by
  obtain ⟨t,s,path⟩ := endOfBlockZ hp hq block []
  have h := iterate_sound path
  rw [viewPair hp q allZero_nil allZero_nil] at h
  exact ⟨t,s,h,stops _ _⟩

theorem growthStep (n : ℕ) : growth (n+1)≤growth n+1 := by
  cases n with
  | zero => decide
  | succ n =>
    rw [growth]
    split <;> omega

theorem growthBound (le : i≤p) : growth p+i≤growth i+p := by
  induction p,le using Nat.le_induction with
  | base => omega
  | succ n _ ih =>
    have := growthStep n
    omega

theorem growthGap (hp : p.Prime) (lo : i<p) (sum : i+j=p+q) :
    q+growth p<j+growth i := by
  have := hp.two_le
  obtain ⟨n,rfl⟩ : ∃ n,p=n+2 := ⟨p-2,by omega⟩
  have bound := growthBound (by omega : i≤n+1)
  rw [growth,ite_eq_left hp]
  omega

/-- No waiting or skipping a finite number of expected decrements
can recover any smaller clean input on this same line. -/
theorem blockMiss (hp : p.Prime) (hq : 2≤q) (block : blocked p q)
    (pos : 1≤i) (lo : i<p) (sum : i+j=p+q) :
    ¬reaches table (pair p q) (pair i j) := by
  obtain ⟨t,s,path,stop⟩ := endOfBlock (hp.two_le.trans' (by decide)) hq block
  have small : blocked i j := fun k a b => block k (by omega) (by omega)
  obtain ⟨v,r,alt,halt⟩ := endOfBlock pos (by omega) small
  exact differentStops path stop alt halt (terminal_ne (growthGap hp lo sum) s r)

/-- Choose q = N! + p. Every member of [q,q+p) then has a proper
divisor in [p,2p). This gives arbitrarily large even test sums. -/
theorem arbitraryMiss (hp : p.Prime) (bound : ℕ) :
    ∃ q : ℕ, bound<q ∧ 2≤q ∧ (p+q)%2=0 ∧ blocked p q ∧
      ∀ i j : ℕ, 1≤i → i<p → i+j=p+q → ¬reaches table (pair p q) (pair i j) := by
  have := hp.two_le
  let n := bound+2*p
  have large : bound+2*p ≤ n.factorial := Nat.self_le_factorial n
  have even := Nat.dvd_iff_mod_eq_zero.mp
    (Nat.dvd_factorial (by decide : 0<2) (by unfold n;omega : 2≤n))
  have block : blocked p (n.factorial+p) := by
    intro j lo hi h
    let d := j-n.factorial
    have dl : 2≤d := by unfold d;omega
    have du : d<j := by unfold d;omega
    have small : d≤n := by have e : n=bound+2*p := rfl; unfold d;omega
    have div := Nat.dvd_factorial (by omega : 0<d) small
    have exactDiv : d∣n.factorial+d := (Nat.dvd_add_right div).mpr (dvd_refl _)
    rw [show n.factorial+d=j by unfold d;omega] at exactDiv
    exact (Nat.prime_def_lt'.mp h).2 d dl du exactDiv
  exact ⟨n.factorial+p,by omega,by omega,by omega,block,
    fun _ _ pos lo sum => blockMiss hp (by omega) block pos lo sum⟩

end TM17.Long
#print axioms TM17.Long.endOfBlockZ
#print axioms TM17.Long.endOfBlock
#print axioms TM17.Long.growthGap
#print axioms TM17.Long.blockMiss
#print axioms TM17.Long.arbitraryMiss
