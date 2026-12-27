import CoupleLaw41
/-! Arbitrary step-closed predicates on absolute head position and full
tape.  No decidability, finite support, or reachability assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace New18.Room.Flow42
open Head Rotor34 Flow41
abbrev Fence := ℤ → FullConf → Prop
def Stable (I : Fence) := ∀ {a : ℤ} {x : FullConf}, I a x → I (a+delta x) (fullStep x)

def block (I : Fence) (k p q : ℕ) := I k (fullPair p q)
def strip (I : Fence) (k p q : ℕ) := I ((k:ℤ)+p) (bar p q)
def edge (I : Fence) (k : ℕ) := block I k 1 (2*k+3)
def top (I : Fence) (k : ℕ) := block I k (2*k+2) 2
variable {I : Fence} {x y : Conf} {a d l r : ℤ} {t k p q : ℕ}

lemma Stable.iterate (h : Stable I) {z : FullConf} (e : I a z) (n : ℕ) :
    I (a+drift z n) (run fullStep z n) := by
  induction n with
  | zero => simpa only [drift,add_zero,run]
  | succ n ih =>
    rw [drift,←add_assoc,run]
    exact h ih

lemma Stable.walk (h : Stable I) (e : I a (readout x)) (v : run step x t=y)
    (w : shift x t=d) : I (a+d) (readout y) := by
  have b := h.iterate e t
  rwa [Flow33.shift_eq,←readout_run,v,w] at b

lemma Stable.box (h : Stable I) (e : I a (readout x)) (b : Box x y t d l r) :
    I (a+d) (readout y) := h.walk e b.reach b.net

lemma Stable.pairs (h : Stable I) (e : block I k p q) {u v : ℕ}
    (b : Box (pair p q) (pair u v) t d l r) : I ((k:ℤ)+d) (fullPair u v) := by
  rw [block,←readout_pair] at e
  rw [←readout_pair]
  exact h.box e b

lemma Stable.home (h : Stable I) (e : I 0 fullBlank) : top I 0 := by
  have b := h.iterate e 26
  rw [zero_add,Mark33.blank_drift,Head.boot.1,full_run,New18.boot,readout_pair] at b
  exact b

theorem Stable.exit_row (h : Stable I) (s : block I k p q) (a : 1≤p) (b : 2≤q)
    (e : p+q=2*k+4) : edge I k ∨ top I (k+1) := by
  by_cases z : Rotor34.Pass p q
  · obtain ⟨_,_,f⟩ := Rotor34.climb b z
    have g := h.pairs s f.box
    rw [show p+q=2*(k+1)+2 by omega,←Nat.cast_succ] at g
    exact Or.inr g
  obtain ⟨_,f⟩ := Rotor34.descend_unit a b z
  have g := h.pairs s f
  rw [show p+q-1=2*k+3 by omega,add_zero] at g
  exact Or.inl g

lemma Stable.fill (h : Stable I) (s : block I k p q) (a : 2≤p) (b : 2≤q)
    (z : ¬(Free p ∧ Free q)) : strip I k p q := by
  rw [block,←readout_pair] at s
  have g := h.box (h.box s (reset_box a b z)) (fill_gap p q)
  rw [show (k:ℤ)+ -2+(p+2)=k+p by omega,solid_read] at g
  exact g

lemma Stable.returned (h : Stable I) (s : strip I k p q) (a : 2≤p) :
    block I k (p-1) (q+1) := by
  rw [strip,←solid_read] at s
  have m := (Head.down (q:=q) a).net
  change shift (reset p q) _ = _ at m
  rw [show 2*p+10=p+4+(p+6) by omega,shift_add,(fill_gap p q).reach,(fill_gap p q).net] at m
  have f : shift (solid p q) (p+6)= -(p:ℤ) := by omega
  have g := h.walk s (after_solid a q) f
  rw [add_neg_cancel_right,readout_pair] at g
  exact g

lemma Stable.lower (h : Stable I) (s : block I k p q) (a : 2≤p) (b : 2≤q)
    (z : ¬(Free p ∧ Free q)) : block I k (p-1) (q+1) :=
  h.returned (h.fill s a b z) a

theorem Stable.lock (h : Stable I) (s : edge I k) :
    ∃ a x, I a x ∧ Locked x := by
  obtain ⟨i,u⟩ := Mark33.capture_unit (2*k+3)
  exact ⟨_,_,h.iterate s i,u⟩

end New18.Room.Flow42
#print axioms New18.Room.Flow42.Stable.exit_row
#print axioms New18.Room.Flow42.Stable.returned
#print axioms New18.Room.Flow42.Stable.lock
