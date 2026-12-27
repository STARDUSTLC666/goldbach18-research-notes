import BoundSkip
import BoundZero
/-! No positive return through a genuine O checkpoint.
The two maxima below are selected only on a hypothesized circuit.
No bound on the width or on the period enters the statement. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace New18.Room.Orbit31

def Far (x : Conf) (M : ℕ) (l : Tape) :=
  ∀ a b, High x M a (false::b) → size a≤size l

variable {x : Conf} {M : ℕ} {l : Tape}

lemma Top.select_far (p : Top x M) {a b : Tape} (h : High x M a b) :
    ∃ u v, High x M u (false::v) ∧ Far x M u := by
  obtain ⟨B,s⟩ := p.bound
  apply greatest (P:=fun u v => High x M u (false::v)) (fun u _ => size u)
    (p.reach_zero h) B
  intro u v g
  have b := s _ g.1
  have e : (checkpoint u (false::v)).l.length=size u := rfl
  omega

lemma Far.force (p : Top x M) (f : Far x M l) {u v : Tape}
    (h : High x M (false::u) v) (le : size l≤size u)
    (strict : size l<size u ∨ v.headD false=true) :
    High x M u (false::v) := by
  rcases h.resolve p _ _ with ⟨a,b,e,lo,lt⟩|g
  · have up := f _ _ e
    have push := size_push u
    rcases strict with sl|one
    · omega
    have := lt one
    omega
  exact ⟨chain g (recoil_zero u v),by rw [marks_zero];exact h.2⟩

lemma Far.no_one (p : Top x M) (f : Far x M l) (r : Tape)
    (h : High x M l (false::true::false::r)) : False := by
  have a : High x M (false::true::false::l) r :=
    ⟨chain h.1 (shift_pair l r),by have e := h.2;simp at e ⊢;omega⟩
  have gt : size l < size (true::false::l) := size_jump l 0
  exact (not_le.mpr gt) (f _ _ (f.force p a gt.le (.inl gt)))

lemma Far.impossible (p : Top x M) (f : Far x M l) (n : ℕ) (r : Tape)
    (h : High x M l (false::(w n ++ false::r))) : False := by
  induction n generalizing r with
  | zero => exact p.no_empty l r h
  | succ n ih =>
    cases n with
    | zero => exact f.no_one p r h
    | succ n =>
      have a : High x M (false::l) (w (n+1) ++ false::true::r) :=
        ⟨chain h.1 (shorten l r n),by have e := h.2;simp at e ⊢;omega⟩
      exact ih (true::r) (f.force p a le_rfl (.inr rfl))

theorem no_list_O (l r : Tape) {p : ℕ} (hp : 0<p)
    (h : run step (R .O (false::l) r) p = R .O (false::l) r) : False := by
  have cy : Circuit (checkpoint l r) := circuit_of_repeat rfl hp h
  obtain ⟨M,a,b,t,e⟩ := select_top l r cy
  obtain ⟨u,v,g,f⟩ := t.select_far e
  obtain ⟨n,z,hz,_⟩ := split_ones v
  exact f.impossible t n z (g.pad (norm_cons hz false))

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.Far.impossible
#print axioms New18.Room.Orbit31.no_list_O
