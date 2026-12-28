import FlowAlarm58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


open Flow54

theorem checkpoint (b : Broken k) (l : 1≤p) (h : p ≤ 2*k+2) :
    pulse ((k:ℤ)-1) (Flow54.start k) (atRow k p-Flow54.start k)=2*k+2-p := by
  induction h using Nat.decreasingInduction with
  | self =>
    rw [show atRow k (2*k+2)=Flow54.start k by simp [atRow,Flow54.start],
      Nat.sub_self,Nat.sub_self,pulse]
  | of_succ p h ih =>
    have c : 2≤other k (p+1) := by unfold other;omega
    have t : p+1+other k (p+1)=2*k+4 := by unfold other;omega
    have e := row_next t (by omega) c
    rw [Nat.add_sub_cancel] at e
    have a : Flow54.start k ≤ atRow k (p+1) := by unfold Flow54.start atRow;omega
    have g := entered b t (by omega) c
    have v := miss_visits (show 2≤p+1 by omega) c (missed b t (by omega) c)
    rw [e,Nat.add_comm (atRow k (p+1)),Nat.add_sub_assoc a,Nat.add_comm (Flow40.ticks _ _),
      pulse_add,ih (by omega),Nat.add_sub_of_le a,sensor g,
      show (k:ℤ)-1-k= -1 by omega,v.1,missWord,spark_add,spark_idle]
    change 2*k+2-(p+1)+(0+1)=_
    omega

lemma travel (x k j : ℕ) (p : 0<x) (l : x≤j) (h : j≤k) :
    later k j+(j-x)*x^3 ≤ later k x := by
  induction j,l using Nat.le_induction with
  | base => simp
  | succ j a ih =>
    have e := Flow56.ordered (show 0 < j by omega) (show j<j+1 by omega) h
    have d := Flow56.baseline (show x≤j+1 by omega)
    have y := ih (by omega)
    rw [show j+1-x=j-x+1 by omega,add_mul,one_mul];omega

theorem warning {T x : ℕ} (w : short T) (v : pos T=k) (a : 2≤x) (l : 4*x+1 ≤ k) :
    ∃ t n, Launch k t ∧ pulse ((k:ℤ)-1) t n=k+1 ∧ t+n+x^4<T := by
  have q := (short_iff _).mp w
  have b := Flow54.forced q (by decide) v
  have d := Flow54.unique_echo q (Flow54.simultaneous b (by decide : 0<1) (by omega)).1 (by decide)
  have y := travel x k (2*x) (by omega) (by omega) (by omega)
  rw [show 2*x-x=x by omega,←pow_succ'] at y
  have e : atRow k (k+1) ≤ later k (2*x) :=
    row_earlier (show 2*(2*x)+2 ≤ k+1 by omega)
  have m := Flow56.ordered (show 0<1 by decide) (show 1<x by omega) (show x≤k by omega)
  have r : Flow54.start k ≤ atRow k (k+1) := by unfold Flow54.start atRow;omega
  refine ⟨_,_,launch b.1,(checkpoint b (show 1≤k+1 by omega) (by omega)).trans (by omega),?_⟩
  change later k (2*x)+x^4 ≤ later k x at y
  omega

end New18.Room.Flow58
#print axioms New18.Room.Flow58.checkpoint
#print axioms New18.Room.Flow58.travel
#print axioms New18.Room.Flow58.warning
