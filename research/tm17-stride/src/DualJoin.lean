import DualView
import DualTrial
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
17-state controller, two unused J0 and Q0 instructions and the TM17 tape semantics.
-/
/-! A single trial entry serves both sides. The two failures reach
the very same left sweep and restore one common pair layout. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Dual
variable {n a p q : ℕ} (o : Hole)

theorem Marker.size (h : Marker n a) : a+1=n/n.minFac := by
  have small := h.proper
  have positive : 0<n := by omega
  have ge := (Nat.minFac_prime (by omega : n≠1)).two_le
  apply le_antisymm
  · obtain ⟨z,hz⟩ := h.divisor
    have big : 2≤z := by
      rcases z with _|_|z
      · rw [Nat.mul_zero] at hz;omega
      · rw [Nat.mul_one] at hz;omega
      · omega
    have minle := Nat.minFac_le_of_dvd (n:=n) big ⟨a+1,by rw [Nat.mul_comm];exact hz⟩
    apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr
    exact (Nat.mul_le_mul_left (a+1) minle).trans hz.ge
  · by_contra! larger
    exact h.maximal _ larger (Nat.div_lt_self positive ge)
      ⟨n.minFac,(Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩

def mark (n : ℕ) : ℕ := n/n.minFac-1
def testTime (n : ℕ) : ℕ := trialCost (n-2) 0
def rejectTime (n : ℕ) : ℕ := testTime n + (n-mark n+2)

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go (table o) (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials o (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

def accepted (n : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (one (n+1) (false::l)) (false::r)

def rejected (n : ℕ) (l r : Bits) : Tape 17 :=
  L 15 (false::l) (one (n+1) (false::r))

theorem primeTest (hp : n.Prime) (l r : Bits) :
    Go (table o) (testTime n) (trial (n-2) 0 l r) (accepted n l r) := by
  obtain ⟨h,g⟩ := test o hp.two_le l r
  rw [h.zero.mpr hp] at g
  exact g

theorem compositeTest (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go (table o) (rejectTime n) (trial (n-2) 0 l r) (rejected n l r) := by
  obtain ⟨h,g⟩ := test o hn l r
  have ne : mark n≠0 := fun z => bad (h.zero.mp z)
  have small := h.proper
  have shift : Go (table o) 1 (gate n (mark n) l r)
      (L 15 (one (n-mark n+1) (false::l)) (one (mark n) (false::r))) := by
    obtain ⟨a,eq⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
    rw [eq]
    rfl
  have sweep := Go.sweepL (show act (table o) 15 true=some (true,false,15) from rfl)
    (n-mark n+1) (false::l) (one (mark n) (false::r))
  unfold one at sweep
  rw [rep_add, show n-mark n+1+mark n=n+1 by omega] at sweep
  exact ((g.plus shift).plus sweep).time (by unfold rejectTime;omega)

/-- The state D reads 0 after the left trial is successful. -/
def midZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (firstWord p l) (false::one (q+1) (false::false::r))

def homeZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 15 (false::false::false::l) (one (p+1) (false::one (q+1) (false::false::r)))

theorem leftTest (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go (table o) (testTime p) (pairZ p q l r) (midZ p q l r) := by
  have h := primeTest o hp (false::false::l) (one (q+1) (false::false::r))
  have := hp.two_le
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

theorem leftFail (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (table o) (rejectTime p) (pairZ p q l r) (homeZ p q l r) := by
  have h := compositeTest o hp bad (false::false::l) (one (q+1) (false::false::r))
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

/-- D0 O1 M1 B1^(q−1) enters at divisor q−1, including q=2. -/
theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table o) (q+2) (midZ p q l r) (trial (q-2) 0 (firstWord p l) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go (table o) 3 (midZ p (e+2) l r)
      (R 1 x (one (e+1) (false::false::r))) := rfl
  have scan := Go.sweepR (show act (table o) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::false::r)
  exact (start.plus scan).time (by omega)

end TM17.Dual
#print axioms TM17.Dual.Marker.size
#print axioms TM17.Dual.test
#print axioms TM17.Dual.compositeTest
#print axioms TM17.Dual.rightEntry
