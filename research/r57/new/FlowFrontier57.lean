import FlowSlice57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {W : Tape} {v : ℕ}


lemma untouched {c : ℤ}
    (d : Blink46.read c (t+n) ≠ Blink46.read c (u+n))
    (e : ∀ i<n, pos (t+i)=pos (u+i) ∧ visit (t+i)=visit (u+i))
    (h : i ≤ n) :
    Blink46.read c (t+i)=Blink46.read c (t+n) ∧ Blink46.read c (u+i)=Blink46.read c (u+n) ∧
      (i<n → pos (t+i) ≠ c) := by
  induction h using Nat.decreasingInduction with
  | self => exact ⟨rfl,rfl,by omega⟩
  | of_succ i l ih =>
    obtain ⟨a,b,_⟩ := ih
    rw [←Nat.add_assoc] at a b
    have v := e i l
    have z : pos (t+i) ≠ c := by
      intro w
      have y := v.2
      rw [on_list,on_list] at y
      rw [Blink46.written w,y] at a
      rw [Blink46.written (v.1.symm.trans w)] at b
      exact d (a.symm.trans b)
    rw [Blink46.stays z] at a
    rw [Blink46.stays (ne_of_eq_of_ne v.1.symm z)] at b
    exact ⟨a,b,fun _ => z⟩

structure Barrier (k t u n : ℕ) : Prop where
  observe : watch t n=watch u n
  right : ∀ i<n, (k:ℤ) ≤ pos (t+i) ∧ (k:ℤ) ≤ pos (u+i)
  memory : ∀ i≤n, Blink46.read ((k:ℤ)-1) (t+i)=true ∧ Blink46.read ((k:ℤ)-1) (u+i)=false
  old : visit (t+n)=(.I,true)
  new : visit (u+n)=(.I,false)
  place : pos (t+n)=(k:ℤ)-1 ∧ pos (u+n)=(k:ℤ)-1

lemma head_bit {c : ℤ} (h : pos t=c) : Blink46.read c t=(visit t).2 := by
  rw [←h,on_list];exact Contact36.by_head _

theorem records_barrier (a : SweepRecord k s b v t W) (g : SweepRecord k s b 0 u W)
    (d : 0 < v) (p : 0 < s) : Barrier k t u (spanTime s b) := by
  have y := identical (a.seen.trans g.seen.symm) (a.beginPos.trans g.beginPos.symm)
    (congrArg Prod.fst (a.initial.trans g.initial.symm))
  have e : visit (t+spanTime s b)=(.I,true) := by rw [a.terminal,decide_eq_true d]
  have f : visit (u+spanTime s b)=(.I,false) := g.terminal
  have l : Blink46.read ((k:ℤ)-1) (t+spanTime s b)=true := by rw [head_bit a.endPos,e]
  have r : Blink46.read ((k:ℤ)-1) (u+spanTime s b)=false := by rw [head_bit g.endPos,f]
  have z {i : ℕ} (h : i ≤ spanTime s b) := untouched (show Blink46.read ((k:ℤ)-1) (t+spanTime s b) ≠ Blink46.read ((k:ℤ)-1) (u+spanTime s b)
    by rw [l,r];decide) y h
  refine ⟨?_,?_,fun _ h => ⟨(z h).1.trans l,(z h).2.1.trans r⟩,e,f,a.endPos,g.endPos⟩
  · funext i
    exact Prod.ext (y i i.isLt).1 (y i i.isLt).2
  intro i h
  rw [←(y i h).1,and_self]
  induction i with
  | zero => rw [Nat.add_zero,a.beginPos];omega
  | succ i ih =>
    have f' := ih (by omega)
    have v' := (z h.le).2.2 h
    rw [←Nat.add_assoc,step_dir] at v' ⊢
    split at v' <;> split <;> first | contradiction | omega

/-- Restricting a collision to any suffix preserves the fixed
separation of the two tape symbols at the first new square. -/
lemma Barrier.drop (h : Barrier k t u n) (l : m≤n) :
    Barrier k (t+(n-m)) (u+(n-m)) m := by
  have w := Nat.sub_add_cancel l
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · funext i
    unfold watch
    rw [Nat.add_assoc,Nat.add_assoc u]
    exact congrFun h.observe ⟨n-m+i.val,by omega⟩
  · intro i f
    rw [Nat.add_assoc,Nat.add_assoc u]
    exact h.right _ (by omega)
  · intro i f
    rw [Nat.add_assoc,Nat.add_assoc u]
    exact h.memory _ (by omega)
  · rw [Nat.add_assoc,w];exact h.old
  · rw [Nat.add_assoc,w];exact h.new
  rw [Nat.add_assoc,Nat.add_assoc u,w];exact h.place

end New18.Room.Flow57
#print axioms New18.Room.Flow57.untouched
#print axioms New18.Room.Flow57.records_barrier
#print axioms New18.Room.Flow57.Barrier.drop
