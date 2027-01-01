import StreamBoot
/-! The G sweep and the N sweep together force a delay of at least 2n. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
namespace QuickStream
open ZeroStart ZeroStart.Ascent ZeroStart.Ascent.S

def hinge (k : Nat) : QZ :=
  ⟨6,[false,false,false],false::false::pad false k [true,false,true,false]⟩
def rightN (k : Nat) (l : Bits) : QZ :=
  ⟨13,l,pad false k [true,false,true,false]⟩
def leftN : Bits := [false,false,true,false,false]

theorem toHinge (n : Nat) (big : 8≤n) :
    run (line n) (n-4) = frame (hinge (n-5)) := by
  have e : line n=pic (Lpos G (pad true (n-4) (pad false 4 []))
      [true,false,true,false]) := by
    rw [show n-4=n-5+1 by omega,pad_s]
    rfl
  rw [e,gWalk _ _ le_rfl,Nat.sub_self,show n-4=n-5+1 by omega,pad_s false (n-5)]
  rfl

theorem nWalk (e t : Nat) (le : t ≤ e) (l : Bits) :
    run (frame (rightN e l)) t = frame (rightN (e-t) (pad true t l)) := by
  induction t generalizing e l with
  | zero =>
    rw [Nat.sub_zero]
    rfl
  | succ t ih =>
    obtain ⟨e,rfl⟩ : ∃ k, e=k+1 := ⟨e-1,by omega⟩
    rw [Nat.succ_sub_succ_eq_sub,←pad_append]
    have m : tinyStep (rightN (e+1) l) = rightN e (true::l) := by
      unfold rightN
      rw [pad_s]
      rfl
    change run (go _) t=_
    rw [frameStep,m]
    exact ih _ (by omega) _

def clearLabel (x : X) : Prop := x.1≠6 ∧ x.1≠12

theorem intermediate (k : Nat) :
    (∀ t, 0<t → t<6 → clearLabel (run (frame (hinge k)) t)) ∧
    run (frame (hinge k)) 6=frame (rightN k leftN) := by
  let r := pad false k [true,false,true,false]
  let u1 : QZ := ⟨7,[false,false],false::false::false::r⟩
  let u2 : QZ := ⟨8,[false],false::true::false::false::r⟩
  let u3 : QZ := ⟨1,[false,false],true::false::false::r⟩
  let u4 : QZ := ⟨1,[true,false,false],false::false::r⟩
  let u5 : QZ := ⟨10,[false,true,false,false],false::r⟩
  have a1 : run (frame (hinge k)) 1=frame u1 := frameStep _
  have a2 : run (frame (hinge k)) 2=frame u2 := by
    rw [show 2=1+1 by rfl,runAdd,a1]
    exact frameStep u1
  have a3 : run (frame (hinge k)) 3=frame u3 := by
    rw [show 3=2+1 by rfl,runAdd,a2]
    exact frameStep u2
  have a4 : run (frame (hinge k)) 4=frame u4 := by
    rw [show 4=3+1 by rfl,runAdd,a3]
    exact frameStep u3
  have a5 : run (frame (hinge k)) 5=frame u5 := by
    rw [show 5=4+1 by rfl,runAdd,a4]
    exact frameStep u4
  have a6 : run (frame (hinge k)) 6=frame (rightN k leftN) := by
    rw [show 6=5+1 by rfl,runAdd,a5]
    exact frameStep u5

  refine ⟨?_,a6⟩
  intro t lo hi
  interval_cases t
  · rw [a1]
    exact (show (7:Fin 16)≠6 ∧ (7:Fin 16)≠12 by decide)
  · rw [a2]
    exact (show (8:Fin 16)≠6 ∧ (8:Fin 16)≠12 by decide)
  · rw [a3]
    exact (show (1:Fin 16)≠6 ∧ (1:Fin 16)≠12 by decide)
  · rw [a4]
    exact (show (1:Fin 16)≠6 ∧ (1:Fin 16)≠12 by decide)
  · rw [a5]
    exact (show (10:Fin 16)≠6 ∧ (10:Fin 16)≠12 by decide)

theorem clearHinge (k t : Nat) (lo : 0<t) (hi : t≤k+8) :
    clearLabel (run (frame (hinge k)) t) := by
  obtain ⟨first,six⟩ := intermediate k
  by_cases a : t<6
  · exact first _ lo a
  rw [show t=6+(t-6) by omega,runAdd,six]
  by_cases b : t-6≤k
  · rw [nWalk _ _ b]
    exact (show (13:Fin 16)≠6 ∧ (13:Fin 16)≠12 by decide)
  rw [show t-6=k+(t-6-k) by omega,runAdd,nWalk _ _ le_rfl,Nat.sub_self,timerFrame]
  have : t-6-k=1 ∨ t-6-k=2 := by omega
  rcases this with e|e
  · rw [e]
    exact (show (2:Fin 16)≠6 ∧ (2:Fin 16)≠12 by decide)
  rw [e]
  exact (show (0:Fin 16)≠6 ∧ (0:Fin 16)≠12 by decide)

theorem middle (n t : Nat) (big : 8≤n) (lo : n-4<t) (hi : t<2*n) :
    clearLabel (run (line n) t) := by
  rw [show t=n-4+(t-(n-4)) by omega,runAdd,toHinge n big]
  exact clearHinge _ _ (by omega) (by omega)

theorem travelCost {n t : Nat} (big : 8≤n) (e : run (line n) t=line (n+2)) :
    2*n≤t := by
  have h := duration big e
  by_contra! short
  exact (middle n t big (by omega) short).1 (congrArg Prod.fst e)

theorem alertCost {n t : Nat} (big : 8≤n) (e : alarm (run (line n) t)) :
    2*n≤t := by
  have h := delay big e
  by_contra! short
  exact (middle n t big (by omega) short).2 e.1
end QuickStream
#print axioms QuickStream.travelCost
#print axioms QuickStream.alertCost
