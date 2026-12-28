import DualBase
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
17-state controller, two unused J0 and Q0 instructions and the TM17 tape semantics.
-/
/-! The input is the previous pair encoding with one more 1 at the right.
The success signal is J on a zero, with two more zeros to its left. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM17.Dual

def pair' (p q : ℕ) : Config 17 :=
  (1,fun i : ℤ => decide (i= -(p:ℤ) ∨ i= -(p:ℤ)-1 ∨ (1≤i ∧ i≤(q:ℤ)+1)))

def signal (p q : ℕ) : Config 17 :=
  (9,fun i : ℤ => decide ((-(q:ℤ)-3≤i ∧ i≤ -3) ∨
    (-(p:ℤ)-(q:ℤ)-5≤i ∧ i≤ -(q:ℤ)-5)))

def pairZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::false::l))
    (false::one (q+1) (false::false::r))

def firstWord (p : ℕ) (l : Bits) := one (p+1) (false::false::false::l)

def signalZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 9 (false::false::one (q+1) (false::firstWord p l)) r

theorem viewPair (p q : ℕ) (hp : 1≤p) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (pairZ p q l r)=pair' p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pair',decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false (p-1) (rep true 2 (zero 3 l)))[j]?.getD false=true ↔ _
    have z : ∀ k, l[k]?.getD false=false := hl
    simp [read_rep,z]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep true (q+1) (zero 2 r))[j]?.getD false=true ↔ _
      have z : ∀ k, r[k]?.getD false=false := hr
      simp [read_rep,z]
      omega

theorem viewSignal (p q : ℕ) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (signalZ p q l r)=signal p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [signal,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false 2 (rep true (q+1) (rep false 1 (rep true (p+1)
      (zero 3 l)))))[j]?.getD false=true ↔ _
    have z : ∀ k, l[k]?.getD false=false := hl
    simp [read_rep,z]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (fun bad => Bool.false_ne_true ((hr 0).symm.trans bad)) (by omega)
    | succ j =>
      have z : (view (signalZ p q l r)).2 (↑(j+1):ℤ)=false := by
        change r.tail[j]?.getD false=false
        rw [List.getElem?_tail]
        exact hr (j+1)
      rw [z]
      exact iff_of_false (by decide) (by omega)

theorem boundary (o : Hole) (q : ℕ) : run (table o) (pair' 1 q) 2=none := by
  have h : (pair' 1 q).2 0=false := by apply decide_eq_false;omega
  have a : (pair' 1 q).2 (-1)=true := by apply decide_eq_true;omega
  change (step (table o) (pair' 1 q)).bind (step (table o))=none
  unfold step
  rw [h]
  simp [table,pair'] at *

end TM17.Dual
#print axioms TM17.Dual.viewPair
#print axioms TM17.Dual.viewSignal
#print axioms TM17.Dual.boundary
