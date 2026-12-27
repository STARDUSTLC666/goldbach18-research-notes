import ForkWatch41
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
/-! D occurs above an exact long run in every successful blank prefix.
Changing at most three leftward cells makes the Q/D signal inevitable. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace New18.Room.Probe42
open Head Control Rotor34 Fork41
variable {x y : FullConf} {k m j : ℕ}

def corridor (k : ℕ) (x : FullConf) :=
  x.1=.D ∧ ∀ j : ℕ, x.2 (-(j:ℤ))=true ↔ j≤k+3

private theorem finishes (k : ℕ) (l : 0<k) :
    corridor k (readout (finish [false] (rtape 2) (k+3) k)) := by
  refine ⟨rfl,?_⟩
  intro j
  cases j with
  | zero =>
    obtain ⟨i,rfl⟩ : ∃ i, k=i+1 := ⟨k-1,by omega⟩
    exact iff_of_true rfl (by omega)
  | succ j =>
    change cell (finish [false] (rtape 2) (k+3) k) (-((j+1:ℕ):ℤ))=true ↔ _
    rw [show -((j+1:ℕ):ℤ)= -(j:ℤ)-1 by omega,cell_left]
    simp only [finish,R,norm_ones,show norm [false,false]=[] by rfl,List.append_nil]
    simp [halfRead,w,List.getElem?_replicate]
    split <;> simp_all <;> omega

def gap (k : ℕ) (x : FullConf) :=
  x.2 (k:ℤ)=false ∧ x.2 ((k:ℤ)+1)=true

private lemma tail (j : ℕ) (r : Tape) (b : Bool) :
    halfRead (w j ++ b::r) j=b ∧ halfRead (w j ++ b::r) (j+1)=r.headD false := by
  simp only [halfRead,w]
  rw [List.getElem?_append_right (by simp),List.length_replicate,Nat.sub_self,
    List.getElem?_append_right (by simp),List.length_replicate,Nat.add_sub_cancel_left]
  cases r <;> exact ⟨rfl,rfl⟩

private theorem finish_gap (k : ℕ) (l : 0<k) :
    gap k (readout (finish [false] (rtape 2) (k+3) k)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  let c := finish [false] (rtape 2) (j+1+3) (j+1)
  change cell c ((j:ℤ)+1)=false ∧ cell c (((j+1:ℕ):ℤ)+1)=true
  rw [cell_right,cell_right]
  unfold c finish R
  rw [ws j,List.cons_append,List.tail_cons,norm_ones j]
  exact tail j [true,true,true] false

theorem enters (g : Good k) (l : 0<k) :
    ∃ t, pos t=2*(k:ℤ)+3 ∧ corridor k (run fullStep fullBlank t) ∧
      gap k (run fullStep fullBlank t) := by
  obtain ⟨t,v⟩ := g.stage
  obtain ⟨u,b,_,e,h⟩ := trace_entry [false] (rtape 2) (by omega : 2≤2*k+2)
  have a : Rotor34.exit 0 (2*k+2-1)=k := by
    rw [show 2*k+2-1=0+2*k+1 by omega,last_exit,zero_add]
  rw [a] at e h
  rw [show b=k+3 by omega,at_pair] at h
  refine ⟨t+u,?_,?_⟩
  · rw [v.offset,h.net];omega
  rw [full_run,run_add,v.atPair,h.reach]
  exact ⟨finishes k l,finish_gap k l⟩

/-- Only overwrite offsets 0 through -(m+5) on the left. -/
def carve (x : FullConf) (m : ℕ) : FullConf :=
  (x.1,fun i => if 0 < i ∨ m+5<(-i).toNat then x.2 i
    else decide ((-i).toNat<m ∨ m<(-i).toNat ∧ (-i).toNat≤m+3))

lemma carved (x : FullConf) (m j : ℕ) :
    (carve x m).2 (-(j:ℤ))=true ↔
      j<m ∨ m<j ∧ j≤m+3 ∨ m+5<j ∧ x.2 (-(j:ℤ))=true := by
  simp only [carve,neg_neg,Int.toNat_natCast]
  split
  · rename_i h
    exact ⟨fun v => .inr (.inr ⟨by omega,v⟩),by rintro (g|g|g);omega;omega;exact g.2⟩
  rw [decide_eq_true_eq]
  tauto

theorem forced (s : x.1=.D) : Word (carve x m) m := by
  refine ⟨s,?_,?_⟩
  · intro j l a
    change (carve x m).2 ((j:ℤ)-m)=true
    rw [show (j:ℤ)-m= -((m-j:ℕ):ℤ) by omega,carved]
    omega
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · change (carve x m).2 ((0:ℤ)-m)=false
    rw [show (0:ℤ)-m= -((m+0:ℕ):ℤ) by omega,Bool.eq_false_iff,Ne,carved]
    omega
  · change (carve x m).2 ((-1:ℤ)-m)=true
    rw [show (-1:ℤ)-m= -((m+1:ℕ):ℤ) by omega,carved]
    omega
  · change (carve x m).2 ((-2:ℤ)-m)=true
    rw [show (-2:ℤ)-m= -((m+2:ℕ):ℤ) by omega,carved]
    omega
  · change (carve x m).2 ((-3:ℤ)-m)=true
    rw [show (-3:ℤ)-m= -((m+3:ℕ):ℤ) by omega,carved]
    omega
  · change (carve x m).2 ((-4:ℤ)-m)=false
    rw [show (-4:ℤ)-m= -((m+4:ℕ):ℤ) by omega,Bool.eq_false_iff,Ne,carved]
    omega
  · change (carve x m).2 ((-5:ℤ)-m)=false
    rw [show (-5:ℤ)-m= -((m+5:ℕ):ℤ) by omega,Bool.eq_false_iff,Ne,carved]
    omega

theorem other_side (h : corridor k x) (p : 0<m) (i : ℤ) (a : 0 ≤ i) :
    (carve x m).2 i=x.2 i := by
  by_cases e : i=0
  · subst i
    have c := (h.2 0).mpr (by omega)
    have d := (carved x m 0).mpr (.inl p)
    simpa using d.trans c.symm
  simp [carve,show 0 < i by omega]

theorem untouched (h : corridor k x) (l : m≤k)
    (d : j≠m) (e : j≠m+4) (f : j≠m+5) :
    (carve x m).2 (-(j:ℤ))=x.2 (-(j:ℤ)) := by
  apply Bool.eq_iff_iff.mpr
  rw [carved,h.2];omega

theorem one_bit (h : corridor k x) (p : 0<k) (i : ℤ) :
    (carve x k).2 i ≠ x.2 i ↔ i= -(k:ℤ) := by
  by_cases a : 0 ≤ i
  · rw [other_side h p i a];simp [show i≠ -(k:ℤ) by omega]
  obtain ⟨j,rfl⟩ : ∃ j : ℕ, i= -(j:ℤ) := ⟨(-i).toNat,by omega⟩
  rw [Ne,Bool.eq_iff_iff,carved,h.2]
  omega

theorem corners (h : corridor k x) (p : 0<m) :
    signal (run fullStep (carve x m) m) ∧ Orbit31.firstLocked (carve x m) (m+20) := by
  have b := forced (m:=m) h.1
  refine ⟨signal_iff.mpr ?_,word_lock b p⟩
  rw [(word_go b p).1]
  exact b.2.2
end New18.Room.Probe42
#print axioms New18.Room.Probe42.enters
#print axioms New18.Room.Probe42.one_bit
#print axioms New18.Room.Probe42.corners
