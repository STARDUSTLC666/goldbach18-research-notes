import MergeGeometry
/-! Timing for the original earlier-residue table with its nine other
controller slots completely free. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace SesameDown.Speed

abbrev Slot := Option (Move 18)

structure Controller where
  e : Slot
  j : Slot
  o : Slot
  p0 : Slot
  p1 : Slot
  q0 : Slot
  q1 : Slot
  r0 : Slot
  r1 : Slot

def Controller.table (c : Controller) :=
  fixed (some (false,true,14)) c.e c.j c.o c.p0 c.p1 c.q0 c.q1 c.r0 c.r1

def Controller.core (c : Controller) : Penultimate c.table :=
  proofCore (some (false,true,14)) c.e c.j c.o c.p0 c.p1 c.q0 c.q1 c.r0 c.r1

variable (c : Controller)

theorem wire : act c.table 3 false = some (false,true,14) := rfl

def free (x : Fin 18) : Prop := x = 4 ∨ 15 ≤ x.val

/-- Of the fixed 1-actions, none can jump left preserving the bit
into O or into a free 1-action. -/
lemma pred {x y : Fin 18} (h : act c.table x true = some (true,false,y))
    (h' : y=14 ∨ free y) : free x := by
  fin_cases x <;> simp [act, Controller.table, fixed, free] at h h' ⊢ <;> omega

/-- H1 is the sole fixed leftward eraser. It leads to I, a rightward state. -/
lemma erase {x y z : Fin 18}
    (a : act c.table x true = some (false,false,y))
    (b : act c.table y true = some (true,false,z)) : free x := by
  fin_cases x <;> simp [act, Controller.table, fixed, free] at a ⊢
  rw [← a] at b
  cases b

lemma distinct {a b x y : Fin 18}
    (u : act c.table a true = some (true,false,x))
    (v : act c.table b true = some (true,false,y)) : x ≠ y → a ≠ b := by
  rintro ne rfl
  rw [u] at v
  cases v
  contradiction

lemma opposite {a b x y : Fin 18}
    (u : act c.table a true = some (true,false,x))
    (v : act c.table b true = some (false,false,y)) : a ≠ b := by
  rintro rfl
  rw [u] at v
  cases v

lemma bottleneck {a b x y e g h : Fin 18}
    (A : act c.table a true = some (true,false,14))
    (B : act c.table b true = some (true,false,a))
    (X : act c.table x true = some (true,false,b))
    (Y : act c.table y true = some (true,false,x))
    (E : act c.table e true = some (false,false,g))
    (G : act c.table g true = some (true,false,h)) : False := by
  have fa := pred c A (.inl rfl)
  have fb := pred c B (.inr fa)
  have fx := pred c X (.inr fb)
  have fy := pred c Y (.inr fx)
  have fe := erase c E G
  have ab := distinct c A B (by unfold free at fa;omega)
  have ax := distinct c A X (by unfold free at fb;omega)
  have ay := distinct c A Y (by unfold free at fx;omega)
  have bx := distinct c B X ab
  have by' := distinct c B Y ax
  have xy := distinct c X Y bx
  have ae := opposite c A E
  have be := opposite c B E
  have xe := opposite c X E
  have ye := opposite c Y E
  unfold free at *
  omega

/-- A single input of sufficiently large first block rules out a pass
of geometric minimum length, even if all nine free actions are tuned
to that input and no other behavior is required. -/
theorem core_floor {p q t : ℕ} (hp : 5 ≤ p) (hq : 2 ≤ q)
    (path : run c.table (gate 3 p q) t = some (pair 14 (p+q) 2)) : p+q+7 ≤ t := by
  by_contra! bad
  obtain ⟨_,w,s,_,f,last,_,trace⟩ := fast_path (wire c) path (by omega)
  change f 0 = 14 at last
  have step (i : ℕ) (l : 1 ≤ i) (u : i ≤ p+q+4)
      (a : i ≤ 4 ∨ i=p+q ∨ i=p+q+1) :
      act c.table (f i) true = some (decide (i ≤ p+q),false,f (i-1)) := by
    have read : (startPass 3 14 p q w s).2 ((i:ℤ)-↑(p+q+4)) = true := by
      simp [startPass,push,gate]
      split_ifs <;> omega
    have write : (pair (14:Fin 18) (p+q) 2).2 i = decide (i ≤ p+q) := by
      simp only [pair,decide_eq_decide]
      omega
    have u := trace i l u
    rw [read,write] at u
    exact u
  have A := step 1 (by decide) (by omega) (by omega)
  have B := step 2 (by decide) (by omega) (by omega)
  have X := step 3 (by decide) (by omega) (by omega)
  have Y := step 4 (by decide) (by omega) (by omega)
  have E := step (p+q+1) (by omega) (by omega) (by omega)
  have G := step (p+q) (by omega) (by omega) (by omega)
  simp only [decide_eq_true (show 1 ≤ p+q by omega), Nat.sub_self,last] at A
  simp only [decide_eq_true (show 2 ≤ p+q by omega)] at B
  simp only [decide_eq_true (show 3 ≤ p+q by omega)] at X
  simp only [decide_eq_true (show 4 ≤ p+q by omega)] at Y
  simp only [decide_eq_false (show ¬p+q+1 ≤ p+q by omega), Nat.add_sub_cancel] at E
  simp only [decide_eq_true (show p+q ≤ p+q by omega)] at G
  exact bottleneck c A B X Y E G

end SesameDown.Speed
#print axioms SesameDown.Speed.core_floor
