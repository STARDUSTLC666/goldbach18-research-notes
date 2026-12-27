import CoupleRows41
/-! At one precise P action per decrement, the gap is absent and the
entire tape is a single interval of ones. The head marks the next gap. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace New18.Room.Flow41
open Head Control Rotor34
variable {k p q a : ℕ}

def bridge (p q : ℕ) := L .C (false::ltape p) (rtape q)
def solid (p q : ℕ) := L .P (ltape p) (true::rtape q)

lemma solid_shape (p q : ℕ) : solid p q=⟨.P,w p,true,w (q+2)⟩ := by
  change Conf.mk .P (norm (w p ++ z 2)) true (norm (w (q+2) ++ z 3)) = _
  rw [norm_ones,norm_ones,norm_zeros,norm_zeros,List.append_nil,List.append_nil]

def bar (p q : ℕ) : FullConf :=
  (.P,fun z => decide (-(p:ℤ)≤z ∧ z≤(q:ℤ)+2))

theorem solid_read (p q : ℕ) : readout (solid p q)=bar p q := by
  rw [solid_shape]
  refine Prod.ext rfl ?_
  funext i
  change cell _ i=decide _
  rcases lt_trichotomy i 0 with a|e|b
  · obtain ⟨n,rfl⟩ : ∃ n : ℕ, i= -(n:ℤ)-1 := ⟨(-i-1).toNat,by omega⟩
    rw [cell_left]
    simp only [halfRead,w,List.getElem?_replicate]
    split <;> simp <;> omega
  · rw [e,cell_middle]
    simp;omega
  obtain ⟨n,rfl⟩ : ∃ n : ℕ, i=(n:ℤ)+1 := ⟨(i-1).toNat,by omega⟩
  rw [cell_right]
  simp only [halfRead,w,List.getElem?_replicate]
  split <;> simp <;> omega

lemma advance_gap (p q : ℕ) :
    Box (reset p q) (bridge p q) (p+3) (p+3:ℤ) 0 (p+3:ℤ) := by
  rw [show p+3=1+(1+(p+1)) by omega]
  apply Trace.pad
  apply Trace.next (Head.into (s:=.D) (a:=false) (b:=false) (t:=.O) rfl []
    (false::(w (p+1) ++ false::rtape q)))
  apply Trace.next (Head.into (s:=.O) (a:=false) (b:=false) (t:=.C) rfl [false]
    (w (p+1) ++ false::rtape q))
  exact Head.east .C rfl (p+1) (z 2) (false::rtape q)
  · omega
  intros;repeat' apply And.intro;all_goals omega

lemma fill_gap (p q : ℕ) :
    Box (reset p q) (solid p q) (p+4) (p+2:ℤ) 0 (p+3:ℤ) := by
  have c := Head.back (s:=.C) (a:=false) (b:=true) (t:=.P) rfl (ltape p) (rtape q)
  exact ((advance_gap p q).next c).pad (by omega) (by intros;repeat' apply And.intro;all_goals omega)

theorem after_solid (hp : 2≤p) (q : ℕ) :
    run step (solid p q) (p+6)=pair (p-1) (q+1) := by
  have h := (Head.down (q:=q) hp).reach
  rw [show 2*p+10=p+4+(p+6) by omega,run_add] at h
  change run step (run step (reset p q) (p+4)) _=_ at h
  rwa [(fill_gap p q).reach] at h

def intact (k p a : ℕ) :=
  visit a=(.P,true) ∧ pos a=k+p ∧
  ∀ z : ℤ, square a z=decide ((k:ℤ)≤z ∧ z≤3*k+6)

lemma whole (e : p+q=2*k+4) (g : Reached a (solid p q) (k+p:ℤ)) : intact k p a := by
  refine ⟨g.stamp,g.head,?_⟩
  intro z
  rw [square,Orbit31.absolute,g.place,g.full,solid_read]
  simp only [bar,decide_eq_decide]
  omega

lemma read_whole (e : p+q=2*k+4) (g : intact k p a) :
    run fullStep fullBlank a=bar p q := by
  have c := congrArg Prod.fst g.1
  refine Prod.ext c ?_
  funext i
  have b := g.2.2 (i+(k+p:ℤ))
  rw [square,Orbit31.absolute,Mark33.blank_drift,g.2.1,add_sub_cancel_right] at b
  rw [b]
  simp only [bar,decide_eq_decide];omega

end New18.Room.Flow41
#print axioms New18.Room.Flow41.solid_read
#print axioms New18.Room.Flow41.after_solid
#print axioms New18.Room.Flow41.whole
