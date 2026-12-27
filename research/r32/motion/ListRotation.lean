import AllCycles
import Glide
/- Every periodic finite list representative either oscillates in
place or is one of five translating blank configurations. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace New18.Room.Orbit31
open Motion
variable {c : Conf} {p : ℕ}

lemma rotate_list (h : run step c p=c) (i : ℕ) :
    run step (run step c i) p=run step c i := by
  rw [←run_add,Nat.add_comm,run_add,h]

lemma indent_O (u : Canonical c) (a : c.s=.O) (b : (readout c).2 (-1)=false) :
    ∃ l r, c=R .O (false::l) r := by
  have v : c.l.headD false=false := by
    change cell c (-1)=false at b
    rw [show (-1:ℤ)= -(0:ℕ)-1 by norm_num,cell_left] at b
    cases h : c.l <;> simp [halfRead,h] at b ⊢
    exact b
  have eq : norm (false::c.l.tail)=c.l := by
    cases y : c.l with
    | nil => rfl
    | cons z l =>
      simp [y] at v
      have g := u.1
      rw [y,v] at g
      rw [v]; exact g
  exact ⟨c.l.tail,c.h::c.r,by simp only [R,List.headD_cons,List.tail_cons,eq,u.2,←a]⟩

theorem no_O (hp : 0<p) (h : run step c p=c) (u : Canonical c) (i : ℕ) :
    (run step c i).s≠.O := by
  intro v
  have k := rotate_list h i
  have e : fullStep (readout (run step (run step c i) (p-1)))=readout (run step c i) := by
    rw [←readout_step]
    change readout (run step (run step c i) (p-1+1))=_
    rw [Nat.sub_add_cancel hp,k]
  have y := enter_O _ (show (fullStep (readout (run step (run step c i) (p-1)))).1=.O by
    rw [e];exact v)
  rw [e] at y
  obtain ⟨l,r,g⟩ := indent_O (NoPort.canon u ⟨i,rfl⟩) v y
  rw [g] at k
  exact no_list_O l r hp k

lemma mulperiod (h : run step c p=c) (i : ℕ) : run step c (p*i)=c := by
  induction i with
  | zero => rfl
  | succ i ih => rw [Nat.mul_succ,run_add,ih,h]


lemma no_turn (hp : 0<p) (h : run step c p=c) (a : ¬NoPort.Both c) : Glide c := by
  unfold NoPort.Both at a
  push Not at a
  obtain ⟨_,⟨k,rfl⟩,d,e⟩ := a
  refine glide hp h ⟨d,fun i => ?_⟩
  have b : k≤p*k := Nat.le_mul_of_pos_left _ hp
  have w := e (p*k-k+i)
  rw [←run_add,←Nat.add_assoc,Nat.add_sub_of_le b,run_add,mulperiod h] at w
  exact w

theorem relative (hp : 0<p) (h : run step c p=c) (u : Canonical c) :
    Glide c ∨ Locked (readout c) := by
  by_cases b : NoPort.Both c
  · have a : NoPort.Away c := ⟨by rintro _ ⟨i,rfl⟩;exact no_O hp h u i,b⟩
    obtain ⟨_,⟨i,rfl⟩,v⟩ := a.leads u
    have e := propagate v (p*i-i)
    have w : i≤p*i := Nat.le_mul_of_pos_left _ hp
    rw [←readout_run,←run_add,Nat.add_sub_of_le w,mulperiod h] at e
    exact .inr ((locked_iff _).mpr e)
  exact .inl (no_turn hp h b)

end New18.Room.Orbit31
#print axioms New18.Room.Orbit31.no_O
#print axioms New18.Room.Orbit31.relative
