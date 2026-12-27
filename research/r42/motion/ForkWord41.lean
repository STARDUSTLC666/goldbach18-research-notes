import ForkBack41
import MarkerLocal
/-! A finite left-hand word that forces a first physical two-cycle.
No restriction is made on the rest of a two-sided tape. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace New18.Room.Fork41
open Motion Orbit31 Time32 Time33
variable {x y : FullConf} {n i : ℕ}

/-- Q reads 0. Reading leftward from the head the six symbols are 011100. -/
def Corner (y : FullConf) := y.1=.Q ∧ y.2 0=false ∧ y.2 (-1)=true ∧
    y.2 (-2)=true ∧ y.2 (-3)=true ∧ y.2 (-4)=false ∧ y.2 (-5)=false

/-- Starting at D, read n ones followed by 011100 towards the left. -/
def Landing (x : FullConf) (n : ℕ) : FullConf := (.Q,fun i => x.2 (i-n))
def Word (x : FullConf) (n : ℕ) :=
  x.1=.D ∧ bar (Landing x n) n ∧ Corner (Landing x n)

private def tile : Conf := ⟨.Q,[true,true,true],false,[]⟩

private lemma tile_crop (h : Corner x) : readout tile=crop (-5) 6 0 x := by
  obtain ⟨s,a,b,c,d,e,f⟩ := h
  refine Prod.ext s.symm ?_
  funext j
  change cell tile j = if -5≤0+j ∧ 0+j < -5+(6:ℤ) then x.2 j else false
  split
  · rcases (show j=0 ∨ j= -1 ∨ j= -2 ∨ j= -3 ∨ j= -4 ∨ j= -5 by omega)
      with rfl|rfl|rfl|rfl|rfl|rfl
    all_goals simp only [a,b,c,d,e,f]; rfl
  by_cases u : 0<j
  · simp [cell,tile,halfRead,show j≠0 by omega,show ¬j<0 by omega]
  rw [show j = -((-j-1).toNat:ℤ)-1 by omega,cell_left]
  simp only [tile,halfRead]
  rw [List.getElem?_eq_none (by simp;omega)]
  rfl

private theorem demo :
    seek (-5) 6 tile 0 0 19=none ∧ Head.shift tile 19= -3 ∧
    (run step tile 19).s=.O ∧ (run step tile 19).h=true ∧
    cell (run step tile 19) 1=true ∧ cell (run step tile 19) 2=false := by
  decide +kernel

lemma crop_portal {x y : FullConf} (e : crop (-5) 6 (0+(-3)) x=crop (-5) 6 (0+(-3)) y)
    (h : Oentry y) : Oentry x := by
  have z (j : ℤ) (lo : 0 ≤ j) (hi : j≤2) : x.2 j=y.2 j := by
    have a := congrFun (congrArg Prod.snd e) j
    change (if (-5:ℤ)≤0+(-3)+j ∧ 0+(-3)+j < -5+(6:ℤ) then x.2 j else false)=
      (if (-5:ℤ)≤0+(-3)+j ∧ 0+(-3)+j < -5+(6:ℤ) then y.2 j else false) at a
    rw [ite_eq_left (by omega),ite_eq_left (by omega)] at a
    exact a
  exact ⟨(congrArg Prod.fst e).trans h.1,(z 0 le_rfl (by decide)).trans h.2.1,
    (z 1 (by decide) (by decide)).trans h.2.2.1,(z 2 (by decide) le_rfl).trans h.2.2.2⟩

lemma transfer {n : ℕ} (h : Corner x)
    (a : seek (-5) 6 tile 0 0 n=none) (b : Head.shift tile n= -3)
    (u : Oentry (readout (run step tile n))) :
    Oentry (run fullStep x n) ∧ drift x n= -3 := by
  have eq := tile_crop h
  have k := (seek_none eq 0 n).mp a
  have copy : crop (-5) 6 0 x=crop (-5) 6 0 (readout tile) := by
    rw [eq]
    exact crop_eq rfl fun j ok => by
      unfold Within at ok
      change _ = if -5≤0+j ∧ 0+j < -5+(6:ℤ) then _ else _
      rw [ite_eq_left (by omega)]
  obtain ⟨d,e⟩ := coupled copy (n:=n) (fun j hj => k j (by omega))
  have r (c : Conf) (n : ℕ) : drift (readout c) n=Head.shift c n := by
    induction n with
    | zero => rfl
    | succ n ih => rw [drift,ih,←readout_run,Head.shift];rfl
  rw [r,b] at d
  rw [d,←readout_run] at e
  exact ⟨crop_portal e u,d⟩

theorem corner_portal (h : Corner x) :
    Oentry (run fullStep x 19) ∧ drift x 19= -3 := by
  obtain ⟨a,b,s,g,f,t⟩ := demo
  exact transfer h a b ⟨s,g,f,t⟩

theorem corner_end (h : Corner y) :
    Oentry (run fullStep y 19) ∧ drift y 20= -2 := by
  obtain ⟨e,d⟩ := corner_portal h
  refine ⟨e,?_⟩
  have q : delta (run fullStep y 19)=1 := by
    rw [delta,dir,Motion.code,e.1,e.2.1];rfl
  rw [show 20=19+1 by rfl,drift,q,d]
  rfl

theorem landing_back (s : x.1=.D) (n : ℕ) : x=back (Landing x n) n .D := by
  refine Prod.ext s ?_
  funext i
  simp [back,Landing]

theorem word_go (h : Word x n) (p : 0<n) :
    run fullStep x n = Landing x n ∧ west x n :=
  (reverse_sweep rfl p h.2.1).mpr (.inl (landing_back h.1 n))

theorem word_entry (h : Word x n) (p : 0<n) :
    Oentry (run fullStep x (n+19)) := by
  rw [run_add,(word_go h p).1]
  exact (corner_end h.2.2).1

theorem word_lock (h : Word x n) (p : 0<n) : firstLocked x (n+20) :=
  (first_iff_portal x (n+19)).mpr (word_entry h p).portal

theorem west_move (h : west x n) : drift x n = -(n:ℤ) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [drift,ih (fun i hi => h i (by omega)),delta,h n (by omega)]
    simp;omega

theorem both_way (s : x.1=.D ∨ x.1=.Q) (t : x.2 0=true) :
    fullStep (.D,x.2) = fullStep x ∧ fullStep (.Q,x.2) = fullStep x := by
  rcases s with a|a <;> simp [fullStep,a,t,action]

private lemma newer (b : bar y n) (u : ℕ) (h : u<n) (s : State) (o : s=.D ∨ s=.Q) :
    fullStep (back y (u+1) s)=back y u .Q := by
  apply (inverseQ rfl).mpr
  have e (v : State) : back y (u+1) v=back (back y u .Q) 1 v := by
    refine Prod.ext rfl ?_
    funext i
    change y.2 (i+((u+1:ℕ):ℤ))=y.2 (i+(1:ℕ)+(u:ℤ))
    apply congrArg y.2;omega
  refine ⟨?_,?_⟩
  · change y.2 (1+(u:ℤ))=true
    rw [show 1+(u:ℤ)=((u+1:ℕ):ℤ) by omega]
    exact b (u+1) (by omega) h
  rcases o with rfl|rfl
  · exact .inl (e .D)
  exact .inr (e .Q)

theorem at_index (h : Word x n) (l : i≤n) :
    run fullStep x i=back (Landing x n) (n-i) (if i=0 then .D else .Q) := by
  induction i with
  | zero => exact landing_back h.1 n
  | succ i ih =>
    rw [run,ih (by omega),ite_eq_right (show i+1≠0 by omega),
      show n-i=n-(i+1)+1 by omega]
    apply newer h.2.1 _ (by omega)
    split <;> simp

def Ambiguous (x : FullConf) :=
  (x.1=.D ∨ x.1=.Q) ∧ x.2 0=true ∧
  fullStep (.D,x.2)=fullStep x ∧ fullStep (.Q,x.2)=fullStep x

theorem mergers (h : Word x n) (l : i<n) :
    Ambiguous (run fullStep x i) := by
  rw [at_index h l.le]
  have s : (if i=0 then State.D else .Q)=.D ∨
      (if i=0 then State.D else .Q)=.Q := by split <;> simp
  have t : (back (Landing x n) (n-i) (if i=0 then .D else .Q)).2 0=true := by
    simp only [back,zero_add]
    exact h.2.1 (n-i) (by omega) (by omega)
  exact ⟨s,t,both_way s t⟩

end New18.Room.Fork41
#print axioms New18.Room.Fork41.corner_end
#print axioms New18.Room.Fork41.word_lock
#print axioms New18.Room.Fork41.mergers
