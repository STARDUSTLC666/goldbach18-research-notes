import Routes
/-! A two-probe obstruction covering every possible least counterexample,
including observers that need not recognize small artificial outputs. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM16.Bridge
open ZeroStart S

def sameBit (n : ℕ) (z : Zipper S) (j : ℤ) :=
  (view z).2 j=(output n).2 j

def duplicate (n : ℕ) (i j : ℤ) : Prop :=
  ∃ z, before z ∧ z.state=Q ∧ sameBit n z i ∧ sameBit n z j

theorem smallTest {n : ℕ} (big : 868 ≤ n) (i : ℤ) (h : ¬sameBit n z83 i) :
    i  ≤  -4 := by
  by_contra a
  apply h
  apply Bool.eq_iff_iff.mpr
  change (view z83).2 i=true ↔ decide (2-(n:ℤ) ≤ i ∧ i ≤ 1)=true
  rw [show (view z83).2 i=true ↔ _ from segment 3 2 i,decide_eq_true_eq]
  omega

theorem wideTest {n : ℕ} (big : 868 ≤ n) (i : ℤ) (l : -866 ≤ i)
    (h : ¬sameBit n lastStrip i) : i=2 ∨ i=3 := by
  by_contra a
  apply h
  apply Bool.eq_iff_iff.mpr
  change (view lastStrip).2 i=true ↔ decide (2-(n:ℤ) ≤ i ∧ i ≤ 1)=true
  rw [lastBits,decide_eq_true_eq]
  omega

theorem negativeTest {n : ℕ} (big : 868 ≤ n) (i j : ℤ) (l : -866 ≤ i) (r : -866 ≤ j)
    (h : ¬sameBit n z83 i) : duplicate n i j := by
  have neg := smallTest big i h
  by_cases a : sameBit n lastStrip j
  · refine ⟨lastStrip,cleanStrip,rfl,?_,a⟩
    by_contra e
    have := wideTest big i l e
    omega
  let d := (-i).toNat
  have u : 4 ≤ d := by omega
  have v : d ≤ 866 := by omega
  obtain ⟨p,q,h4,h8,e4,e8⟩ := twoSamples d u v
  have e : (output n).2 i=true := decide_eq_true (by omega)
  have pos : i=Int.negSucc (d-1) := by omega
  rcases wideTest big j r a with rfl|rfl
  · refine ⟨phase8 p q,h8,rfl,?_,?_⟩
    · unfold sameBit
      rw [e,pos]
      exact e8
    · change false=decide (2-(n:ℤ) ≤ 2 ∧ (2:ℤ) ≤ 1)
      simp
  · refine ⟨phase4 p q,h4,rfl,?_,?_⟩
    · unfold sameBit
      rw [e,pos]
      change (false::side p (q-1)).getD (d-1) false=true
      rw [show d-1=d-2+1 by omega]
      exact e4
    · change false=decide (2-(n:ℤ) ≤ 3 ∧ (3:ℤ) ≤ 1)
      simp

theorem duplicateAll {n : ℕ} (big : 868 ≤ n) (i j : ℤ) (l : -866 ≤ i) (r : -866 ≤ j) :
    duplicate n i j := by
  by_cases a : sameBit n z83 i
  · by_cases b : sameBit n z83 j
    · exact ⟨z83,good83,rfl,a,b⟩
    obtain ⟨z,w,q,t,h⟩ := negativeTest big j i r l b
    exact ⟨z,w,q,h,t⟩
  exact negativeTest big i j l r a

theorem localTwoFail {n : ℕ} (big : 868 ≤ n) (i : ℤ) (next : Bool → ℤ)
    (f : S → Bool → Bool → Bool) (l : -866 ≤ i) (r : -866 ≤ next ((output n).2 i))
    (accept : test i next f (output n)=true) :
    ∃ t x, trace t=some x ∧ (∀ j,j ≤ t → ¬Event j) ∧ test i next f x=true := by
  obtain ⟨z,⟨t,run,b⟩,q,a,c⟩ := duplicateAll big i (next ((output n).2 i)) l r
  refine ⟨t,view z,run,b,?_⟩
  unfold test
  rw [show (view z).1=Q from q,show (view z).2 i=_ from a,
      show (view z).2 (next ((output n).2 i))=_ from c]
  exact accept

/-- If this two-probe observer accepts the first genuine signal, it
also accepts an earlier frame of the very same blank-tape run. -/
theorem premature {t : ℕ} {x : Frame} (a : First t) (e : trace t=some x)
    (i : ℤ) (next : Bool → ℤ) (f : S → Bool → Bool → Bool)
    (l : -866 ≤ i) (r : -866 ≤ next (x.2 i)) (accept : test i next f x=true) :
    ∃ k y, k<t ∧ trace k=some y ∧ test i next f y=true := by
  obtain ⟨n,b,h,_⟩ := decode a
  rw [e] at h
  cases Option.some.inj h
  have size := large b.1
  obtain ⟨k,y,run,no,u⟩ := localTwoFail (n:=n) (by omega) i next f l r accept
  exact ⟨k,y,lt_of_not_ge (fun w => no t w a.1),run,u⟩

end TM16.Bridge
#print axioms TM16.Bridge.localTwoFail
#print axioms TM16.Bridge.premature
