import Filter56
/-! On a false positive at p=2 the wrong update cannot be corrected
later. Indefinite progress holds independently of Goldbach. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace Goldbach18.Port56
variable {b : Bool} {p q : ℕ} {x y : Config 18}
def Live (b : Bool) (x : Config 18) := ∀ n, run (engine b) x n ≠ none

lemma longer (h : reaches (engine b) x y) (n : ℕ) (h0 : run (engine b) x n=none) :
    ∃ m, m<n ∧ run (engine b) y m=none := by
  obtain ⟨t,ht,r⟩ := h
  by_cases e : n≤t
  · rw [show t=n+(t-n) by omega,run_add,h0] at r
    contradiction
  refine ⟨n-t,by omega,?_⟩
  rw [show n=t+(n-t) by omega,run_add,r] at h0
  exact h0

lemma back (h : reaches (engine b) x y) (g : Live b y) : Live b x := by
  intro n u
  obtain ⟨m,_,f⟩ := longer h n u
  exact g m f

theorem live (b : Bool) (p : ℕ) (hp : 2≤p) : Live b (pair 14 p 2) := by
  intro n
  induction n using Nat.strong_induction_on generalizing p with
  | ind n ih =>
    intro e
    obtain ⟨m,r,u⟩ := longer (climb b p hp) n e
    exact ih m r (p+2) (by omega) u

theorem forever (b : Bool) : Live b (blank 5) :=
  back ⟨32,by decide,boots b⟩ (live b 2 le_rfl)

theorem noUnit (g : Live b x) (q : ℕ) : ¬reaches (engine b) x (pair 14 1 q) := by
  rintro ⟨t,_,r⟩
  apply g (t+(6+1))
  rw [run_add _ _ t,r]
  change run (engine b) (pair 14 1 q) (6+1)=none
  change (run (engine b) (pair 14 1 q) 6).bind (step (engine b))=none
  rw [show run (engine b) (pair 14 1 q) 6=some (output 17 (q+1)) from unit _ _]
  exact halt (filterRows b) (q+1)

theorem at_two (hq : 2≤q) :
    reaches (engine b) (pair 14 2 q) (pair 14 1 (q+1)) ↔ ¬accept b q := by
  have w := (works b).updates 2 q le_rfl hq
  constructor
  · intro r h
    have g := back (w.1 ⟨accepts_two b,h⟩) (live b (2+q) (by omega))
    exact noUnit g _ r
  intro h
  exact w.2 (fun z => h z.2)

theorem wrong (b : Bool) : ¬pairRules (engine b) 14 := by
  intro r
  have h := (r 2 25 le_rfl (by decide)).2 (by decide +kernel)
  exact (at_two (q:=25) (b:=b) (by decide)).mp h (by cases b <;> unfold accept mode <;> decide +kernel)

theorem parityTrap : ¬reaches (engine false) (pair 14 2 9) (pair 14 1 10) :=
  fun h => (at_two (q:=9) (b:=false) (by decide)).mp h (by unfold accept mode; decide)

theorem thirdTrap : ¬reaches (engine true) (pair 14 2 8) (pair 14 1 9) :=
  fun h => (at_two (q:=8) (b:=true) (by decide)).mp h (by unfold accept mode; decide)

theorem infiniteTrap (b : Bool) (i : ℕ) :
    ¬(25+30*i).Prime ∧
    ¬reaches (engine b) (pair 14 2 (25+30*i)) (pair 14 1 (26+30*i)) := by
  constructor
  · intro h
    have d : 5 ∣ 25+30*i := ⟨5+6*i,by ring⟩
    have := (Nat.dvd_prime h).mp d
    omega
  rw [show 26+30*i=25+30*i+1 by omega,at_two (by omega)]
  unfold accept
  cases b <;> simp only [mode,Bool.false_eq_true,↓reduceIte] <;> omega

end Goldbach18.Port56
#print axioms Goldbach18.Port56.infiniteTrap
#print axioms Goldbach18.Port56.forever
#print axioms Goldbach18.Port56.at_two
#print axioms Goldbach18.Port56.wrong
#print axioms Goldbach18.Port56.parityTrap
#print axioms Goldbach18.Port56.thirdTrap
