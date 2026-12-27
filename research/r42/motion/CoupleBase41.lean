import RawStage40
/-! Two configurations occurring before a decrement. One has moved the
head to the second block, one has rewound it to two cells before the first.
Both have the complete absolute tape of the original pair. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow41
open Control Rotor34 Head
variable {p q : ℕ}

def reset (p q : ℕ) := L .D [false] (false::(w (p+1) ++ false::rtape q))

def rightBlock (p q : ℕ) := entry (ltape p) (z 2) q

lemma right_shape (p q : ℕ) : rightBlock p q=⟨.O,false::w (p+1),true,w q⟩ := by
  change Conf.mk .O (push false (norm (w (p+1) ++ z 2))) true
    (norm (w q ++ false::z 2)) = _
  rw [norm_ones,norm_zeros,List.append_nil,norm_ones]
  change Conf.mk .O (push false (w (p+1))) true (w q ++ norm (z 3))=_
  rw [norm_zeros,List.append_nil,ws p]
  rfl

lemma right_cell (p q : ℕ) (i : ℤ) :
    cell (rightBlock p q) i=(fullPair p q).2 (i+p+2) := by
  rw [right_shape]
  rcases lt_trichotomy i 0 with a|e|b
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i= -(n:ℤ)-1 := ⟨(-i-1).toNat,by omega⟩
    rw [cell_left]
    cases n with
    | zero => simp [halfRead,fullPair];omega
    | succ n =>
      simp only [halfRead,List.getElem?_cons_succ,w,List.getElem?_replicate,fullPair]
      split <;> simp <;> omega
  · rw [e,cell_middle]
    simp [fullPair]
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i=(n:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
  rw [cell_right]
  simp only [halfRead,w,List.getElem?_replicate,fullPair]
  split <;> simp <;> omega

lemma slide (x : Conf) {t : State} (e : action x.s x.h=(x.h,true,t)) (i : ℤ) :
    cell (step x) i = cell x (i+1) := by
  have v := congrArg (fun y : FullConf => y.2 i) (readout_step x)
  change cell (step x) i=(fullStep (readout x)).2 i at v
  rw [v]
  simp only [fullStep,readout,cell_middle,e,ite_true]
  split
  · rename_i r;rw [r,cell_middle]
  rfl

lemma reset_cell (p q : ℕ) (i : ℤ) :
    cell (reset p q) (i+2)=(fullPair p q).2 i := by
  have d : action (reset p q).s (reset p q).h=((reset p q).h,true,.O) := rfl
  have o : action (step (reset p q)).s (step (reset p q)).h=
      ((step (reset p q)).h,true,.C) := rfl
  rw [show i+2=i+1+1 by omega,←slide _ d,←slide _ o,←readout_pair,←at_pair]
  unfold reset
  rw [flipL,rstep (s:=.D) (a:=false) (b:=false) (t:=.O) rfl,
    rstep (s:=.O) (a:=false) (b:=false) (t:=.C) rfl]
  rfl

def stripe (p q : ℕ) (z : ℤ) :=
  (-(p:ℤ)-2≤z ∧ z≤ -2) ∨ ((q:ℤ)+2≤z ∧ z≤(q:ℤ)+p+2)

theorem initial_diff (p q : ℕ) (i : ℤ) :
    (fullPair q p).2 i≠cell (rightBlock p q) i ↔ stripe p q i := by
  rw [right_cell]
  simp only [fullPair,ne_eq,decide_eq_decide,stripe]
  omega

end New18.Room.Flow41
#print axioms New18.Room.Flow41.right_cell
#print axioms New18.Room.Flow41.reset_cell
#print axioms New18.Room.Flow41.initial_diff
