import Counting70
/-! Explicit arithmetic progressions of consecutive rows on which no
prime pair can have the smaller term bounded by B. -/
set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Uniform

def stride (B L : ℕ) := (2*(B+L)+4).factorial
def offset (B L t : ℕ) := (t+1) * stride B L + B

theorem offsetLarge (B L t : ℕ) : t < offset B L t := by
  have h : 0 < stride B L := Nat.factorial_pos _
  have u := Nat.mul_le_mul_left (t+1) h
  unfold offset
  omega

theorem offsetStep (B L t : ℕ) : offset B L (t+1) = offset B L t + stride B L := by
  unfold offset
  ring

theorem gap (B L t j : ℕ) (hj : j < L) : ¬ Small B (offset B L t + j) := by
  rintro ⟨p,q,h,hp,hq,small⟩
  let d := 2*(B+j)+4-min p q
  have lower : 2≤d := by unfold d;omega
  have upper : d≤2*(B+L)+4 := by unfold d;omega
  have div : d ∣ stride B L := Nat.dvd_factorial (by omega) upper
  have pos : 0 < (t+1)*stride B L := Nat.mul_pos (by omega) (Nat.factorial_pos _)
  have eq : max p q = 2*((t+1)*stride B L) + d := by
    unfold d
    unfold offset at h
    omega
  have div' : d ∣ max p q := by
    rw [eq]
    exact dvd_add (dvd_mul_of_dvd_right (dvd_mul_of_dvd_right div _) _) dvd_rfl
  have big : (max p q).Prime := by rcases max_choice p q with e|e <;> simp [e,hp,hq]
  exact (Nat.prime_def_lt'.mp big).2 d lower (by omega) div'

end TM17.Uniform
#print axioms TM17.Uniform.offsetLarge
#print axioms TM17.Uniform.offsetStep
#print axioms TM17.Uniform.gap
