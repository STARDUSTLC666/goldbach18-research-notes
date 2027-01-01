import StreamWindow
/-! The actual 16-state boot takes exactly 175 steps to reach the G cut. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace QuickStream
open ZeroStart ZeroStart.Ascent ZeroStart.Ascent.S
abbrev QZ := Zipper (Fin 16)
def frame (z : QZ) : X := (z.state,cells z.back z.fore)
def tinyStep (z : QZ) := swing z.back z.fore (table z.state (front z.fore))

theorem frameStep (z : QZ) : go (frame z)=frame (tinyStep z) := by
  rcases z with ⟨q,l,r⟩
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [go,frame,c,tinyStep]
  cases table q (front r) with
  | mk w p =>
    rcases p with ⟨d,q⟩
    cases d
    · exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
    · exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

def timer : Nat → QZ → QZ
  | 0,z => z
  | d+1,z => timer d (tinyStep z)

theorem timerFrame (d : Nat) (z : QZ) : run (frame z) d = frame (timer d z) := by
  induction d generalizing z with
  | zero => rfl
  | succ d ih =>
    change run (go (frame z)) d = _
    rw [frameStep]
    exact ih _

def clear : Nat → QZ → Bool
  | 0,_ => true
  | d+1,z =>
    if z.state=12 ∧ front z.fore=false ∧ front z.fore.tail=false
    then false else clear d (tinyStep z)

theorem clearFrame (d : Nat) (z : QZ) (h : clear d z=true) :
    ∀ t, t<d → ¬alarm (run (frame z) t) := by
  induction d generalizing z with
  | zero => simp
  | succ d ih =>
    rw [clear] at h
    split at h
    · contradiction
    rename_i hz
    rintro (_|t) ht
    · intro a
      apply hz
      refine ⟨a.1,?_,?_⟩
      · exact List.headD_eq_getD.trans a.2.1
      exact List.headD_eq_getD.trans ((after_tail _ _).trans a.2.2)
    change ¬alarm (run (go (frame z)) t)
    rw [frameStep]
    exact ih _ h _ (by omega)


theorem chain {x y z : X} {d e : Nat}
    (a : Quiet x y d) (b : Quiet y z e) : Quiet x z (d+e) := by
  refine ⟨by rw [runAdd,a.1,b.1],?_⟩
  intro t lt
  by_cases h : t<d
  · exact a.2 t h
  rw [show t=d+(t-d) by omega,runAdd,a.1]
  exact b.2 _ (by omega)

theorem short {x y : QZ} {d : Nat} (h : timer d x=y) (c : clear d x=true) :
    Quiet (frame x) (frame y) d := ⟨by rw [timerFrame,h],clearFrame _ _ c⟩

/- Explicit intermediate pictures keep the kernel reductions small. -/
def z0 : QZ := ⟨0,[],[]⟩
def z7 : QZ := ⟨1,[false],[true,false,true,true]⟩
def z14 : QZ := ⟨14,[false,false],[false,true,true]⟩
def z21 : QZ := ⟨14,[false,false,false,false],[true,true]⟩
def z28 : QZ := ⟨8,[false],[false,true,false,true,false,true]⟩
def z35 : QZ := ⟨0,[false,false,false,true,false,false],[true,false]⟩
def z42 : QZ := ⟨3,[false,false,true,false,true,false,false],[false]⟩
def z49 : QZ := ⟨7,[false,true,false,false],[true,false,true,true,false]⟩
def z56 : QZ := ⟨12,[true,true,false,false,false],[false,true,true,false]⟩
def z63 : QZ := ⟨7,[true,false,false,false],[true,false,false,true,false]⟩
def z70 : QZ := ⟨1,[true,true,true,false,false],[false,false,true,false]⟩
def z77 : QZ := ⟨8,[true,true,false,false],[true,true,false,true,false]⟩
def z84 : QZ := ⟨0,[false,true,false,true,true,false,false],[true,false]⟩
def z91 : QZ := ⟨11,[true,true,false,true,false,false],[false,true,false]⟩
def z98 : QZ := ⟨7,[true,false,true,false,false],[true,false,true,false]⟩
def z105 : QZ := ⟨11,[true,true,true,false,false,false],[false,true,false]⟩
def z112 : QZ := ⟨7,[true,true,false,false,false],[true,false,true,false]⟩
def z119 : QZ := ⟨1,[true,true,false,false],[true,true,false,true,false]⟩
def z126 : QZ := ⟨5,[false,true,true,true,true,false,false],[false,true,false]⟩
def z133 : QZ := ⟨7,[false,false],[true,true,true,true,false,true,true,false]⟩
def z140 : QZ := ⟨1,[true,true,true,true,false],[true,false,true,true,false]⟩
def z147 : QZ := ⟨14,[false,true,true,true,true,false],[false,true,true,false]⟩
def z154 : QZ := ⟨15,[true,true,false],[false,true,true,true,true,true,false]⟩
def z161 : QZ := ⟨4,[],[false,false,true,true,true,true,true,true,true,false]⟩
def z168 : QZ := ⟨14,[true,true,false,false,false,false],[true,true,true,true,false]⟩
def z175 : QZ := ⟨6,[true,true,true,false,false,false,false],[true,true,false,true]⟩

set_option maxRecDepth 8192 in
theorem bootTime : Quiet start (line 8) 175 := by
  have a : frame z0=start := by
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [frame,z0,cells,start]
  have b : frame z175=line 8 := by
    refine Prod.ext rfl (funext (fun i => ?_))
    cases i with
    | negSucc k => rfl
    | ofNat k => exact (SameBits.extend [true,true,false,true] 1).symm k
  rw [←a,←b]
  have h0 : Quiet (frame z0) (frame z7) 7 := short rfl rfl
  have h7 : Quiet (frame z7) (frame z14) 7 := short rfl rfl
  have h14 : Quiet (frame z14) (frame z21) 7 := short rfl rfl
  have h21 : Quiet (frame z21) (frame z28) 7 := short rfl rfl
  have h28 : Quiet (frame z28) (frame z35) 7 := short rfl rfl
  have h35 : Quiet (frame z35) (frame z42) 7 := short rfl rfl
  have h42 : Quiet (frame z42) (frame z49) 7 := short rfl rfl
  have h49 : Quiet (frame z49) (frame z56) 7 := short rfl rfl
  have h56 : Quiet (frame z56) (frame z63) 7 := short rfl rfl
  have h63 : Quiet (frame z63) (frame z70) 7 := short rfl rfl
  have h70 : Quiet (frame z70) (frame z77) 7 := short rfl rfl
  have h77 : Quiet (frame z77) (frame z84) 7 := short rfl rfl
  have h84 : Quiet (frame z84) (frame z91) 7 := short rfl rfl
  have h91 : Quiet (frame z91) (frame z98) 7 := short rfl rfl
  have h98 : Quiet (frame z98) (frame z105) 7 := short rfl rfl
  have h105 : Quiet (frame z105) (frame z112) 7 := short rfl rfl
  have h112 : Quiet (frame z112) (frame z119) 7 := short rfl rfl
  have h119 : Quiet (frame z119) (frame z126) 7 := short rfl rfl
  have h126 : Quiet (frame z126) (frame z133) 7 := short rfl rfl
  have h133 : Quiet (frame z133) (frame z140) 7 := short rfl rfl
  have h140 : Quiet (frame z140) (frame z147) 7 := short rfl rfl
  have h147 : Quiet (frame z147) (frame z154) 7 := short rfl rfl
  have h154 : Quiet (frame z154) (frame z161) 7 := short rfl rfl
  have h161 : Quiet (frame z161) (frame z168) 7 := short rfl rfl
  have h168 : Quiet (frame z168) (frame z175) 7 := short rfl rfl
  exact (chain h0 (chain h7 (chain h14 (chain h21 (chain h28 (chain h35 (chain h42 (chain h49 (chain h56 (chain h63 (chain h70 (chain h77 (chain h84 (chain h91 (chain h98 (chain h105 (chain h112 (chain h119 (chain h126 (chain h133 (chain h140 (chain h147 (chain h154 (chain h161 h168))))))))))))))))))))))))
end QuickStream
#print axioms QuickStream.bootTime
