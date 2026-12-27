import ShortSkip
/-! Cubic rank from the first moment, the left boundary and the
within-block phase. All estimates are valid on raw configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace New18.Room.Time32.Short
open Orbit31

def rankZ (m : ℕ) (x : Conf) : ℤ :=
  T x + (6*(m:ℤ)+5)*(mass x:ℤ) + 2*((m:ℤ)+1)^2
def rank (m : ℕ) (x : Conf) := (rankZ m x).toNat*(m+2)+phase m x

lemma wt_nonneg (l : Tape) : 0≤wt l := by
  induction l with
  | nil => exact le_rfl
  | cons b l ih => rw [wt];omega

lemma wt_max (l : Tape) (m : ℕ) (h : l.length≤m) : wt l≤2*(m:ℤ)*m := by
  have aux (t : Tape) (ht : t.length≤m) : wt t ≤ 2*(m:ℤ)*t.length := by
    induction t with
    | nil => simp [wt]
    | cons b t ih =>
      have le := (small_marks (b::t)).trans ht
      simp at ht
      have p := ih (by omega)
      rw [wt,List.length_cons]
      push_cast
      linarith
  exact (aux l h).trans (mul_le_mul_of_nonneg_left (by exact_mod_cast h) (by positivity))

lemma bounds {x : Conf} {m : ℕ} (h : Wide m x) :
    0≤rankZ m x ∧ rankZ m x<16*((m:ℤ)+2)^2 := by
  obtain ⟨a,b,_,_⟩ := h.bounds
  have ma : (mass x:ℤ) ≤ m := by exact_mod_cast a
  have mb : ((here x).1:ℤ) ≤ m := by exact_mod_cast b
  unfold Wide at h
  have z : x.l.tail.length≤m := by simp;omega
  have v : (x.h::x.r).length≤m := by simp;omega
  have lo := wt_nonneg x.l.tail
  have hi := wt_max x.l.tail m z
  have lo' := wt_nonneg (x.h::x.r)
  have hi' := wt_max (x.h::x.r) m v
  have w : H x ≤ (m:ℤ)+1 := by
    have sz : size x.l.tail ≤ m+1 := by
      exact (small_norm (false::x.l.tail)).trans (by simp;omega)
    exact (height_hi _ _).trans (by omega)
  have f : -1≤H x := by unfold H height;split <;> omega
  have u := mul_le_mul_of_nonneg_right w (Int.natCast_nonneg (mass x))
  have p := mul_le_mul_of_nonneg_right f (Int.natCast_nonneg (mass x))
  have d := mul_le_mul_of_nonneg_left ma (Int.natCast_nonneg m)
  unfold rankZ T P
  constructor <;> nlinarith

lemma under {x : Conf} {m : ℕ} (h : Wide m x) : rank m x<16*(m+2)^3 := by
  have z := (bounds h).2
  have small : (rankZ m x).toNat < 16*(m+2)^2 := by
    have a : rankZ m x < ((16*(m+2)^2:ℕ):ℤ) := by push_cast;exact z
    have b : 0<16*(m+2)^2 := by positivity
    omega
  rw [pow_succ,←mul_assoc]
  exact fill small h.bounds.2.2.2

lemma rises {x y : Conf} {m : ℕ} (h : Wide m x) (g : Up x y) :
    rank m x<rank m y := by
  obtain ⟨a,b,_,d⟩ := h.bounds
  have init := (bounds h).1
  unfold rank
  apply digit d
  rcases g with ⟨f,t⟩|⟨f,u|⟨u,v,w⟩⟩
  · left
    have delta : (mass x:ℤ)+1≤mass y := by omega
    have val := mul_le_mul_of_nonneg_left delta (Int.natCast_nonneg m)
    have z : rankZ m x<rankZ m y := by
      unfold rankZ T
      have m₁ : (mass x:ℤ)≤m := by omega
      have m₂ : ((here x).1:ℤ)≤m := by omega
      have m₃ := Int.natCast_nonneg (here y).1
      linarith
    omega
  · left
    have z : rankZ m x<rankZ m y := by unfold rankZ;rw [f];omega
    omega
  right
  refine ⟨by unfold rankZ;rw [f,u],?_⟩
  unfold Wide at h
  unfold phase
  cases q : y.h <;> simp [q,v] at w ⊢ <;> omega

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.rises
#print axioms New18.Room.Time32.Short.under
