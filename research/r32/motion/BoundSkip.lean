import BoundSingle
/-! From an O checkpoint, every proper block is either skipped intact
or rewound intact. The right suffix strictly shortens under skips.
The normalized left half strictly grows even if it used to be empty. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31
open Control
variable {x : Conf} {M : ℕ}

lemma High.pad {l r t : Tape} (h : High x M l r) (g : norm r=norm t) : High x M l t :=
  ⟨by rw [←same_right g];exact h.1,by rw [←marks_eq g];exact h.2⟩

lemma same_recoil {r t : Tape} (g : norm r=norm t) (l : Tape) :
    recoil l r=recoil l t := by simp [recoil,L,norm_cons g false]

lemma High.large (p : Top x M) {l r : Tape} {k : ℕ}
    (h : High x M l (w (k+1) ++ false::r)) : 2≤k := by
  cases k with
  | zero => exact False.elim (p.no_single l r h)
  | succ k =>
    cases k with
    | zero => exact False.elim (p.no_two l r h.1)
    | succ k => omega

lemma High.fork (p : Top x M) {l r : Tape} {k : ℕ}
    (h : High x M l (w (k+1) ++ false::r)) :
    High x M (w (k+1) ++ false::l) r ∨ Go x (recoil l (w (k+1) ++ false::r)) := by
  have rule := block beginBlock beginTrial iteration endTrial l r k (h.large p)
  by_cases e : k.Prime
  · left
    have g := chain h.1 (weaken (rule.1 e))
    refine ⟨chain g (into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl _ _),?_⟩
    have y := h.2
    simp at y ⊢
    omega
  right
  obtain ⟨u,b,eu,f⟩ := rule.2 e
  have g := chain (chain h.1 (weaken f)) (rewind _ _ _ _)
  rw [eu] at g
  exact g

def Ahead (x : Conf) (M : ℕ) (l r : Tape) :=
  ∃ a b, High x M a (false::b) ∧ size l ≤ size a ∧
    (r.headD false=true → size l < size a)

lemma High.resolve (p : Top x M) (l r : Tape) (h : High x M l r) :
    Ahead x M l r ∨ Go x (recoil l r) := by
  generalize e : r.length=j
  induction j using Nat.strong_induction_on generalizing l r with
  | ind j ih =>
    obtain ⟨n,t,g,lt⟩ := split_ones r
    have a := h.pad g
    cases n with
    | zero =>
      left
      refine ⟨l,t,a,le_rfl,?_⟩
      intro z
      rw [←nh,g,nh] at z
      cases z
    | succ k =>
      rw [same_recoil g]
      rcases a.fork p with u|b
      · rcases ih t.length (by omega) _ t u rfl with ⟨c,d,H,le,_⟩|s
        · have more := lt_of_lt_of_le (size_jump l k) le
          exact .inl ⟨c,d,H,more.le,fun _ => more⟩
        · exact .inr (chain s (recoil_ones l t k))
      · exact .inr b

lemma Top.reach_zero (p : Top x M) {l r : Tape} (h : High x M l r) :
    ∃ a b, High x M a (false::b) := by
  rcases h.resolve p l r with ⟨a,b,v,_⟩|e
  · exact ⟨a,b,v⟩
  obtain ⟨a,b,v,u⟩ := recoil_done l r
  exact ⟨a,b,chain e v,by rw [marks_zero,u];exact h.2⟩

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.High.resolve
#print axioms New18.Room.Orbit31.Top.reach_zero
