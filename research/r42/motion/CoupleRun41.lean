import CoupleWrite41
import RawPulse40
/-! Exact blank-orbit slots. Their positions use only the movement
box, and their durations come from explicit rotor transitions. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace New18.Room.Flow41
open Head Contact36 Rotor34 Mark33 Orbit31 Finset
variable {k p q a b i : ℕ} {x y : Conf} {c d l u : ℤ}

structure Reached (t : ℕ) (x : Conf) (c : ℤ) : Prop where
  config : run step blank t=x
  head : pos t=c

lemma Reached.follow (w : Reached a x c) (e : Box x y i d l u) :
    Reached (a+i) y (c+d) := by
  refine ⟨by rw [run_add,w.config,e.reach],?_⟩
  rw [pos,shift_add,w.config,e.net,show shift blank a=c from w.head]

lemma Reached.full (w : Reached a x c) : run fullStep fullBlank a=readout x := by
  rw [full_run,w.config]

lemma Reached.place (w : Reached a x c) : drift fullBlank a=c := by
  rw [blank_drift,w.head]

lemma Reached.bit (w : Reached a x c) (z : ℤ) : absolute fullBlank a z=cell x (z-c) := by
  rw [absolute,w.full,w.place];rfl

lemma Reached.later (w : Reached a x c) (i : ℕ) :
    drift fullBlank (a+i)=c+shift x i := by
  rw [blank_drift,pos,shift_add,w.config,show shift blank a=c from w.head]

lemma Reached.stamp (w : Reached a x c) :
    ((run fullStep fullBlank a).1,(run fullStep fullBlank a).2 0)=token x := by
  rw [w.full];rfl

def other (k p : ℕ) := 2*k+4-p
def atRow (k p : ℕ) :=
  Flow40.clock k+∑ r∈Ioc p (2*k+2),Flow40.ticks r (other k r)

lemma missed (h : Broken k) (s : p+q=2*k+4) (a : 2≤p) (b : 2≤q) :
    ¬Flow40.tests p q := by
  intro f
  exact h.2 ⟨p,q,a,b,by omega,by omega,f⟩

lemma row_next (s : p+q=2*k+4) (a : 2≤p) (b : 2≤q) :
    atRow k (p-1)=atRow k p+Flow40.ticks p q := by
  unfold atRow
  rw [show Ioc (p-1) (2*k+2)=insert p (Ioc p (2*k+2)) by
    ext i;simp only [mem_insert,mem_Ioc];omega,
    sum_insert (by simp),show other k p=q by unfold other;omega]
  omega

lemma start_pos (h : Broken k) : pos (Flow40.clock k)=k := by
  obtain ⟨t,v⟩ := h.1.stage
  have f := Flow40.exhausted (by omega) (by decide) h.2
  rw [show 2*k+2+2-1=2*k+3 by omega] at f
  have g := Flow40.unit_time h (t:=t+Flow40.march (2*k+2) 2)
    (by rw [run_add,v.atPair,f])
  rw [Flow40.clock] at g
  rw [←Nat.add_right_cancel g,v.atPos]

theorem entered (h : Broken k) (s : p+q=2*k+4) (a : 1≤p) (b : 2≤q) :
    Reached (atRow k p) (pair p q) k := by
  have eq : q=other k p := by unfold other;omega
  subst q
  have e : p≤2*k+2 := by unfold other at b;omega
  clear s b
  induction e using Nat.decreasingInduction with
  | self =>
    rw [show atRow k (2*k+2)=Flow40.clock k by simp [atRow],
      show other k (2*k+2)=2 by unfold other;omega]
    exact ⟨Flow40.start h.1,start_pos h⟩
  | of_succ p b ih =>
    have c : 2≤other k (p+1) := by unfold other;omega
    have t : p+1+other k (p+1)=2*k+4 := by unfold other;omega
    have y := row_next t (by omega) c
    have z := ih (by omega)
    rw [Nat.add_sub_cancel] at y
    rw [y]
    refine ⟨?_,?_⟩
    · rw [run_add,z.config,Flow40.tick_down (by omega) c (missed h t (by omega) c),
        Nat.add_sub_cancel,show other k (p+1)+1=other k p by unfold other;omega]
    obtain ⟨n,_,w⟩ := Rotor34.drop (by omega) c (missed h t (by omega) c)
    have e := z.follow w
    have r := Flow40.tick_down (by omega) c (missed h t (by omega) c)
    have l : ¬Rotor34.Pass p (other k (p+1)+1) := by
      rintro ⟨i,j,x,y,d,f,g⟩
      exact h.2 ⟨i,j,x,y,by omega,by omega,g⟩
    have g := Flow40.exhausted a (by omega) l
    rw [show p+(other k (p+1)+1)-1=2*k+3 by omega] at g
    have o := Flow40.unit_time h (t:=atRow k (p+1)+n+Flow40.march p (other k (p+1)+1))
      (by rw [run_add,e.config,Nat.add_sub_cancel,g])
    have m := Flow40.unit_time h (t:=atRow k (p+1)+Flow40.ticks (p+1) (other k (p+1))+
        Flow40.march p (other k (p+1)+1))
      (by rw [run_add,run_add,z.config,r,Nat.add_sub_cancel,g])
    rw [Nat.add_right_cancel (m.trans o.symm),e.head,add_zero]

end New18.Room.Flow41
#print axioms New18.Room.Flow41.start_pos
#print axioms New18.Room.Flow41.entered
