import RawStage
/-! Compute the last entry to D on the right-hand block by following
the head rotor. All positions are absolute, with the initial head at zero. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace New18.Room.Fork41
open Head Control Rotor34
variable {k n p q : ℕ}

theorem turn (t a r : ℕ) : rotate t a (t+r)=r := by
  induction t generalizing a with
  | zero => rw [rotate,zero_add]
  | succ t ih => rw [Nat.succ_add,rotate,ih]

theorem last_exit (t b : ℕ) : Rotor34.exit t (t+2*b+1)=t+b := by
  induction b generalizing t with
  | zero => rw [Rotor34.exit,turn_back];simp
  | succ b ih =>
    rw [Rotor34.exit,turn,ite_eq_right (by omega)]
    rw [show t+2*(b+1)=t+1+2*b+1 by omega,ih]
    omega

private theorem to_two (hp : 2≤p) (hq : 2≤q) (no : ¬Pass p q) :
    ∃ u, run step (pair p q) u = pair 2 (p+q-2) ∧ shift (pair p q) u=0 := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases s : p=2
    · subst p
      exact ⟨0,by rw [run,show 2+q-2=q by omega],rfl⟩
    have w : ¬(Free p ∧ Free q) := fun v => no ⟨p,q,hp,hq,rfl,le_rfl,v⟩
    obtain ⟨i,_,a⟩ := Rotor34.drop hp hq w
    obtain ⟨t,e,b⟩ := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega)
      (mt (tail_test hp w).mpr no)
    refine ⟨i+t,?_,?_⟩
    · rw [run_add,a.reach,e,show p-1+(q+1)-2=p+q-2 by omega]
    rw [shift_add,a.net,a.reach,b,add_zero]

theorem before_final (v : Broken k) :
    ∃ t, run step blank t = pair 2 (2*k+2) ∧ pos t=(k:ℤ) := by
  obtain ⟨i,a⟩ := v.1.stage
  obtain ⟨u,w,l⟩ := to_two (by omega) (by decide) v.2
  exact ⟨i+u,by rw [run_add,a.atPair,w,Nat.add_sub_cancel],
    by rw [a.offset,l,add_zero]⟩

theorem broken_pos (v : Broken k) : 1≤k := by
  by_contra! h
  have z : k=0 := by omega
  subst k
  exact v.2 ⟨2,2,by decide,by decide,rfl,le_rfl,free_two,free_two⟩

def tailBits : Tape := [false,true,true,true]

def startD (k : ℕ) (r : Tape) : Conf := ⟨.D,w (k+3) ++ tailBits,true,r⟩

theorem showD (h : 1≤k) :
    finish (ltape 2) (z 2) (k+3) k = startD k (w (k-1)) := by
  obtain ⟨j,rfl⟩ : ∃ j, k=j+1 := ⟨k-1,by omega⟩
  unfold finish R startD
  rw [norm_ones,ws j,List.cons_append,List.tail_cons,norm_ones]
  simp only [Nat.add_sub_cancel]
  rw [show norm (false::z 2)=[] by rfl,List.append_nil]
  rfl

theorem compulsory (v : Broken k) :
    ∃ t, run step blank t = startD k (w (k-1)) ∧ pos t=2*(k:ℤ)+7 := by
  obtain ⟨i,a,h⟩ := before_final v
  obtain ⟨s,_,trace⟩ := Rotor34.clear [false] (rtape (2*k+2)) (by decide : 2≤2) free_two
  rw [at_pair] at trace
  obtain ⟨t,b,_,e,y⟩ := trace_entry (ltape 2) (z 2) (by omega : 2≤2*k+2)
  have eq : Rotor34.exit 0 (2*k+2-1)=k := by
    rw [show 2*k+2-1=0+2*k+1 by omega,last_exit,zero_add]
  rw [eq] at e y
  rw [show b=k+3 by omega,showD (broken_pos v)] at y
  have g := trace.next ((Head.second 2 (2*k+2)).next y)
  refine ⟨i+(s+(1+t)),by rw [run_add,a,g.reach],?_⟩
  unfold pos at h ⊢
  rw [shift_add,h,a,g.net]
  omega

end New18.Room.Fork41
#print axioms New18.Room.Fork41.last_exit
#print axioms New18.Room.Fork41.compulsory
