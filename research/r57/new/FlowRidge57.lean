import FlowMount57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


open Control

lemma advance_shift (l r : Tape) (u s a b : ℕ) :
    shift (inner l r (u+1) s a (b+1)) (wave s b).length= -1 := by
  rw [wave_size,show 2*s+2*b+7=1+(s+(1+(b+1+(1+(1+(b+(1+(s+1)))))))) by omega]
  exact (Head.advance l r u s a b).net

/-- The read word for m consecutive sweeps is independent of the
unexamined part of the left block and both external tails. -/
lemma traverse (m s a b : ℕ) :
    ∃ W : Tape, W.length=m*(2*(s+m)+2*b+5) ∧ ∀ l r : Tape, ∀ u : ℕ,
      TraceBits (inner l r (u+m) s a (b+m)) W (inner l r u (s+m) (a+m) b) ∧
      shift (inner l r (u+m) s a (b+m)) W.length= -(m:ℤ) := by
  induction m generalizing s a with
  | zero =>
    refine ⟨[],by simp,?_⟩
    exact fun _ _ _ => ⟨⟨rfl,rfl⟩,rfl⟩
  | succ m ih =>
    obtain ⟨W,y,v⟩ := ih (s+1) (a+1)
    refine ⟨wave s (b+m) ++ W,?_,?_⟩
    · rw [List.length_append,wave_size,y,Nat.succ_mul m,show s+1+m=s+(m+1) by omega];omega
    intro l r u
    rw [←Nat.add_assoc u m,←Nat.add_assoc b m,
      show s+(m+1)=s+1+m by omega,show a+(m+1)=a+1+m by omega]
    have d := wave_trace l r (u+m) s a (b+m)
    refine ⟨d.next (v l r u).1,?_⟩
    rw [List.length_append,shift_add,d.endAt,advance_shift,(v l r u).2];omega

theorem ridge (p : 0 < s) (b : ℕ) :
    ∃ W : Tape, (W++wave s b).length=spanTime s b ∧ ∀ q u,
      TraceBits (mount q u s b) (W++wave s b) (foot q u s b) ∧
      shift (mount q u s b) (W++wave s b).length= -(s:ℤ) := by
  obtain ⟨W,y,v⟩ := traverse (s-1) 1 0 (b+1)
  rw [show 1+(s-1)=s by omega,show 2*s+2*(b+1)+5=pace s b by unfold pace;omega] at y
  refine ⟨W,?_,?_⟩
  · rw [List.length_append,y,show (wave s b).length=pace s b from wave_size _ _,
      ←Nat.succ_mul,show (s-1).succ=s by omega];rfl
  intro q u
  have a := v [false] (rtape q) (u+1)
  rw [show 1+(s-1)=s by omega,zero_add,show u+1+(s-1)=u+s by omega,
    show b+1+(s-1)=b+s by omega] at a
  have w := wave_trace [false] (rtape q) u s (s-1) b
  rw [Nat.sub_add_cancel p] at w
  refine ⟨a.1.next w,?_⟩
  rw [mount,List.length_append,shift_add,a.1.endAt,a.2,advance_shift];omega

lemma foot_bit (q u s b : ℕ) :
    Contact36.token (foot q u s b)=(.I,decide (0 < u)) := by
  cases u <;> rfl

lemma mount_state (q u b : ℕ) (p : 0 < s) :
    Contact36.token (mount q u s b)=(.I,true) := by
  obtain ⟨s,rfl⟩ : ∃ j,s=j+1 := ⟨s-1,by omega⟩
  rfl

end New18.Room.Flow57
#print axioms New18.Room.Flow57.traverse
#print axioms New18.Room.Flow57.ridge
