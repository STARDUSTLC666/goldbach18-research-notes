import CoupleBase41
/-! Compare two windows on the same orbit, translating the later one
by d. The entire set of tape disagreements is invariant until the
first read of one of those cells. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace New18.Room.Flow41
open Orbit31 Motion
variable {x : FullConf} {a b i n : ℕ} {d : ℤ}

def agree (x : FullConf) (a b : ℕ) (d z : ℤ) :=
  absolute x a z=absolute x b (z+d)

structure Aligned (x : FullConf) (a b : ℕ) (d : ℤ) (i : ℕ) : Prop where
  state : (run fullStep x (a+i)).1=(run fullStep x (b+i)).1
  head : drift x (b+i)=drift x (a+i)+d
  tape : ∀ z, agree x (a+i) (b+i) d z ↔ agree x a b d z

lemma Aligned.symbol (s : Aligned x a b d i) :
    (run fullStep x (a+i)).2 0=(run fullStep x (b+i)).2 0 ↔ agree x a b d (drift x (a+i)) := by
  rw [←s.tape,agree,absolute,absolute,s.head,sub_self,sub_self]

lemma Aligned.action_eq (s : Aligned x a b d i) (v : agree x a b d (drift x (a+i))) :
    Motion.code (run fullStep x (a+i))=Motion.code (run fullStep x (b+i)) := by
  rw [Motion.code,Motion.code,s.state,s.symbol.mpr v]

lemma Aligned.next (s : Aligned x a b d i) (v : agree x a b d (drift x (a+i))) :
    Aligned x a b d (i+1) := by
  have e := s.action_eq v
  refine ⟨?_,?_,?_⟩
  · rw [←Nat.add_assoc,←Nat.add_assoc,run,run]
    exact congrArg (fun c : Bool×Bool×State => c.2.2) e
  · rw [←Nat.add_assoc,←Nat.add_assoc,drift,drift,s.head]
    have f : delta (run fullStep x (a+i))=delta (run fullStep x (b+i)) := by
      rw [delta,dir,e];rfl
    rw [f];omega
  intro z
  rw [←Nat.add_assoc,←Nat.add_assoc,agree,write,write,s.head,e]
  by_cases g : z=drift x (a+i)
  · rw [g,ite_eq_left rfl,ite_eq_left rfl]
    exact iff_of_true rfl v
  rw [ite_eq_right g,ite_eq_right (by omega : ¬z+d=drift x (a+i)+d)]
  exact s.tape z

lemma align (state : (run fullStep x a).1=(run fullStep x b).1)
    (head : drift x b=drift x a+d)
    (fresh : ∀ i<n, agree x a b d (drift x (a+i))) :
    Aligned x a b d n := by
  induction n with
  | zero => exact ⟨state,head,fun _ => Iff.rfl⟩
  | succ n ih =>
    exact (ih (fun j u => fresh _ (by omega))).next (fresh n (by omega))

theorem Aligned.changes (s : Aligned x a b d i) (z : ℤ) :
    absolute x (a+i) z=absolute x a z ↔
      absolute x (b+i) (z+d)=absolute x b (z+d) := by
  have f := s.tape z
  unfold agree at f
  generalize absolute x (a+i) z=r at f ⊢
  generalize absolute x (b+i) (z+d)=t at f ⊢
  generalize absolute x a z=p at f ⊢
  generalize absolute x b (z+d)=q at f ⊢
  cases r <;> cases t <;> cases p <;> cases q <;> simp_all

end New18.Room.Flow41
#print axioms New18.Room.Flow41.align
#print axioms New18.Room.Flow41.Aligned.changes
