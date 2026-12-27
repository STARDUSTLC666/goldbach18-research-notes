import CoupleRun41
/-! The first rewind exits a shared local window at exactly its final
instant. A successful left test shifts the same intact tape to the
right-block entry. Every rejected pair returns to D0 at offset -2. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace New18.Room.Flow41
open Head Control Rotor34
variable {p q i : ℕ}

def lag (q : ℕ) := Flow36.cost q+Flow40.backCost q
def gate (p : ℕ) := Flow36.cost p+1
def stop (l r : Tape) (q : ℕ) := L .D l (false::(w (q+1) ++ false::r))

theorem rewind_end (l r : Tape) (hq : 2≤q) (v : ¬Free q) :
    Box (entry l r q) (stop l r q) (lag q) (-2) (-2) (q+1:ℤ) ∧
    ∀ i<lag q, -1≤shift (entry l r q) i ∧ shift (entry l r q) i≤(q:ℤ)+1 := by
  obtain ⟨j,b,f,d,e⟩ := Flow40.blocked_clock l r hq v
  have y := Head.rewind l r j b
  rw [f,d] at y
  have z : Box (entry l r q) (stop l r q) (lag q) (-2) (-2) (q+1:ℤ) :=
    (e.next y).pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)
  refine ⟨z,?_⟩
  intro i w
  refine ⟨?_,(z.fits w.le).2⟩
  by_cases h : i≤Flow36.cost q
  · exact (e.fits h).1
  rw [show i=Flow36.cost q+(i-Flow36.cost q) by omega,shift_add,e.reach,e.net]
  have := (Contact36.bound (finish l r j (b+1)) (i-Flow36.cost q)).1
  unfold lag at w;omega

theorem blocked_left (hq : 2≤q) (v : ¬Free q) (p : ℕ) :
    Box (pair q p) (reset q p) (lag q) (-2) (-2) (q+1:ℤ) ∧
    ∀ i<lag q, -1≤shift (pair q p) i ∧ shift (pair q p) i≤(q:ℤ)+1 := by
  have h := rewind_end [false] (rtape p) hq v
  rw [at_pair] at h
  exact h

lemma to_second (hp : 2≤p) (h : Free p) (q : ℕ) :
    Box (pair p q) (rightBlock p q) (gate p) (p+2:ℤ) (-1) (p+2:ℤ) := by
  have y := Flow36.cost_spec hp h [false] (rtape q)
  rw [at_pair] at y
  exact (y.next (Head.second p q)).pad (by omega)
    (by intros;repeat' apply And.intro;all_goals omega)

def delay (p q : ℕ) :=
  if Contact36.cut p=0 then gate p+lag q+(p+2) else lag p

lemma ending (p q : ℕ) (v : ¬Flow40.tests p q) :
    Flow40.ticks p q=delay p q+(2*p+10) := by
  unfold Flow40.ticks delay lag gate
  by_cases h : Contact36.cut p=0
  · rw [ite_eq_left h,ite_eq_left h,ite_eq_right (fun s => v ⟨h,s⟩)];omega
  rw [ite_eq_right h,ite_eq_right h];omega

theorem reset_box (hp : 2≤p) (hq : 2≤q) (v : ¬Flow40.tests p q) :
    Box (pair p q) (reset p q) (delay p q) (-2) (-2) (p+q+3:ℤ) := by
  by_cases h : Contact36.cut p=0
  · rw [delay,ite_eq_left h]
    have s := (rewind_end (ltape p) (z 2) hq (fun t => v ⟨h,t⟩)).1
    have y := Head.rewind [false] (rtape q) p 0
    exact (((to_second hp h q).next s).next y).pad (by omega)
      (by intros;repeat' apply And.intro;all_goals omega)
  rw [delay,ite_eq_right h]
  exact (blocked_left hp h q).1.pad rfl (by intros;constructor <;> omega)

end New18.Room.Flow41
#print axioms New18.Room.Flow41.rewind_end
#print axioms New18.Room.Flow41.reset_box
