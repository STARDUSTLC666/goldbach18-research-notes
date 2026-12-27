import ShortTotal
/-! Obstruction to quadratic-range affine ranks of the specific form
used here. This is not a lower bound on actual O-visit counts. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 6400
namespace New18.Room.Time32.Short
open Orbit31

def metric (m : ℕ) (f : ℕ → ℕ → ℤ) (c d : ℤ) (x : Conf) :=
  f (mass x) (here x).1 + c * P x + d * (phase m x : ℤ)

def seedA := R .D [] [false,true,true,true,false,true]
def seedB := R .D [] [false,false,true,true,false]

def Segment (m : ℕ) (x : Conf) (n : ℕ) :=
  Canonical x ∧ (step x).s=.O ∧ (run step x n).s=.O ∧ 1<n ∧
  (∀ i : Fin n, 1 < i.val → (run step x i.val).s ≠ .O) ∧
  (∀ i : Fin (n+1), Wide m (run step x i.val))

def Increasing (m : ℕ) (r : Conf → ℤ) :=
  ∀ x n, Segment m x n → r (step x) < r (run step x n)

lemma segA : Segment 6 seedA 13 := by
  unfold Segment Canonical Wide
  decide +kernel
lemma segB : Segment 6 seedB 12 := by
  unfold Segment Canonical Wide
  decide +kernel

lemma Segment.widen {x : Conf} {n m p : ℕ} (s : Segment m x n) (e : m ≤ p) :
    Segment p x n :=
  ⟨s.1,s.2.1,s.2.2.1,s.2.2.2.1,s.2.2.2.2.1,fun i => Nat.le_trans (s.2.2.2.2.2 i) e⟩

lemma diffA (m : ℕ) (f : ℕ → ℕ → ℤ) (c d : ℤ) :
    metric m f c d (run step seedA 13) - metric m f c d (step seedA) = 4*d := by
  change f 4 0 + c * 22 + d * 4 - (f 4 0 + c * 22 + d * 0) = _
  ring

lemma diffB (m : ℕ) (f : ℕ → ℕ → ℤ) (c d : ℤ) :
    metric m f c d (run step seedB 12) - metric m f c d (step seedB) =
      2*c-((m:ℤ)+1)*d := by
  change f 2 0 + c * 8 + d * 0 - (f 2 0 + c * 6 + d * ↑(m+1:ℕ)) = _
  push_cast
  ring

theorem forced_weight {m : ℕ} {f : ℕ → ℕ → ℤ} {c d : ℤ} (lo : 6≤m)
    (g : Increasing m (metric m f c d)) : 1≤d ∧ (m:ℤ)+2≤2*c := by
  have a := sub_pos.mpr (g _ _ (segA.widen lo))
  have b := sub_pos.mpr (g _ _ (segB.widen lo))
  rw [diffA] at a
  rw [diffB] at b
  have e : 1≤d := by omega
  have h := mul_le_mul_of_nonneg_left e (show (0:ℤ)≤(m:ℤ)+1 by omega)
  exact ⟨e,by omega⟩

def Appears (m : ℕ) (x : Conf) :=
  ∃ y, Canonical y ∧ step y=x ∧ x.s=.O ∧ Wide m x ∧ Wide m y

lemma appears {m : ℕ} (r : Tape) (b : r.length+1≤m) : Appears m (checkpoint [] r) := by
  refine ⟨R .D [] (false::r),⟨rfl,norm_twice _⟩,rstep
    (show action .D false=(false,true,.O) from rfl) [] r,rfl,?_,?_⟩
  · change 0+(norm r.tail).length+1≤m
    have h := small_norm r.tail
    simp at h;omega
  · change 0+(norm r).length+1≤m
    have h := small_norm r
    omega

lemma high_low (m : ℕ) (f : ℕ → ℕ → ℤ) (c d : ℤ) (p : ℕ) :
    metric m f c d (checkpoint [] (true::(z p ++ w p))) -
      metric m f c d (checkpoint [] (true::w p)) = 2*c*(p:ℤ)^2 := by
  have ms : marks (w p)=p := by simpa using marks_w p []
  unfold metric
  rw [here_ck,here_ck,P_ck,P_ck,mass_checkpoint,mass_checkpoint]
  simp [frame,mark,height,ms,phase,checkpoint,R]
  ring

theorem range_lower {m : ℕ} {f : ℕ → ℕ → ℤ} {c d : ℤ} (lo : 6≤m)
    (g : Increasing m (metric m f c d)) (p : ℕ) (h : 2*p+2≤m) :
    ∃ x y, Appears m x ∧ Appears m y ∧
      ((m:ℤ)+2)*(p:ℤ)^2 ≤ metric m f c d y - metric m f c d x := by
  refine ⟨_,_,appears (true::w p) (by simp [w];omega),
    appears (true::(z p ++ w p)) (by simp [w,z];omega),?_⟩
  rw [high_low]
  exact mul_le_mul_of_nonneg_right (forced_weight lo g).2 (sq_nonneg _)

end New18.Room.Time32.Short
#print axioms New18.Room.Time32.Short.forced_weight
#print axioms New18.Room.Time32.Short.range_lower
