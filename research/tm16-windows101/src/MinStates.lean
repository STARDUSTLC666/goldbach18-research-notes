import FreeTape
import Window0
import Window1
import Window2
import Window3
import Window4
import Window5
/-! Padding also excludes every smaller state alphabet. -/
set_option autoImplicit false
set_option maxRecDepth 28000
set_option maxHeartbeats 18000000
namespace Windows
variable {n : ℕ}

def liftRule (h : n ≤ 16) (m : Machine n) : Machine 16 := fun s b =>
  if l : s.val < n then
    (m ⟨s.val,l⟩ b).map fun (w,d,u) => (w,d,u.castLE h)
  else none

theorem same (h : n ≤ 16) (m : Machine n) (s : Fin n) (x : ℤ → Bool)
    (z : Sample) (i k : ℕ) :
    follows z (liftRule h m) (s.castLE h) x i k = follows z m s x i k := by
  induction k generalizing i s x with
  | zero => rfl
  | succ k ih =>
    rw [follows,follows]
    simp only [liftRule,Fin.val_castLE,dite_eq_left s.isLt,Fin.eta]
    cases m s (x 0) with
    | none => rfl
    | some a =>
      obtain ⟨w,d,u⟩ := a
      simp only [Option.map_some]
      exact congrArg (fun a => (w == writeBit z i) && (d == direction z i) && a) (ih u _ _)

def Requires17 (z : Sample) : Prop :=
  ∀ {k : ℕ} (m : Machine k) (s : Fin k) (x : ℤ → Bool), Emits z m s x → 17 ≤ k

theorem lower (z : Sample) (g : test z [] [] 16 z.size = true)
    (no : ∀ (m : Machine 16) (q : Q), ¬Consistent z m q) : Requires17 z := by
  intro k m s x ok
  by_contra! small
  have h : k ≤ 16 := by omega
  apply ban z g no (liftRule h m) (s.castLE h) x
  unfold Emits
  rw [same]
  exact ok

theorem lower0 : Requires17 sample0 := lower _ (by decide +kernel) forbidden0
theorem lower1 : Requires17 sample1 := lower _ (by decide +kernel) forbidden1
theorem lower2 : Requires17 sample2 := lower _ (by decide +kernel) forbidden2
theorem lower3 : Requires17 sample3 := lower _ (by decide +kernel) forbidden3
theorem lower4 : Requires17 sample4 := lower _ (by decide +kernel) forbidden4
theorem lower5 : Requires17 sample5 := lower _ (by decide +kernel) forbidden5
end Windows
