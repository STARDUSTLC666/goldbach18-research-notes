import FlowPin60
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}



def driftBit (s : State) (b : Bool) : ℤ :=
  if (action s b).2.1 then 1 else -1
def afterBit (s : State) (b : Bool) := (action s b).2.2

/-- Two opposite changes at distance four force the two closing actions.
Only the head displacement and the initial/final changes are used. -/
lemma four_table (s : State) (a b d : Bool) :
    let u := afterBit s false
    let v := afterBit u a
    let w := afterBit v b
    let y := afterBit w d
    (action s false).1=true →
    (action y true).1=false →
    driftBit s false + driftBit u a + driftBit v b + driftBit w d = 0 →
    (w,d)=(.E,false) ∧ y=.J ∧
      ((v,b)=(.R,false) ∨ (v,b)=(.E,true) ∧ (u,a)=(.E,true)) := by
  cases s <;> cases a <;> cases b <;> cases d <;> decide +kernel

lemma rises (g : Rise c t) :
    pos t=c ∧ (mark t).2=false ∧ (action (mark t).1 false).1=true := by
  have z : pos t=c := by
    by_contra! h
    exact Bool.noConfusion (g.2.symm.trans ((Blink46.stays h).trans g.1))
  have r : (mark t).2=false := by rw [←by_head,z]; exact g.1
  exact ⟨z,r,by rw [←r,←Blink46.written z];exact g.2⟩

def Burst (c : ℤ) (t : ℕ) := Rise c t ∧ Blink46.Drop c (t+4)

lemma moves (t : ℕ) : pos (t+1)=pos t+driftBit (mark t).1 (mark t).2 := rfl

theorem trace_four (g : Burst c t) :
    pos (t+4)=c ∧ mark (t+3)=(.E,false) ∧ mark (t+4)=(.J,true) ∧
    (mark (t+2)=(.R,false) ∨ mark (t+2)=(.E,true) ∧ mark (t+1)=(.E,true)) := by
  obtain ⟨p,u,z⟩ := rises g.1
  obtain ⟨q,v,w⟩ := Blink46.falls g.2
  have h := four_table (mark t).1 (mark (t+1)).2 (mark (t+2)).2 (mark (t+3)).2
  dsimp only at h
  have a : afterBit (mark t).1 false=(mark (t+1)).1 := by rw [←u]; exact (Blink46.state _).symm
  have b (j : ℕ) : afterBit (mark j).1 (mark j).2=(mark (j+1)).1 := (Blink46.state _).symm
  rw [a,b (t+1),show t+1+1=t+2 by omega,b (t+2),show t+2+1=t+3 by omega,b (t+3)] at h
  have d := q
  rw [moves (t+3),moves (t+2),moves (t+1),moves t,u] at d
  obtain ⟨r,l,s⟩ := h z w (by omega)
  exact ⟨q,r,Prod.ext l v,s⟩
end New18.Room.Flow60

#print axioms New18.Room.Flow60.four_table
#print axioms New18.Room.Flow60.trace_four
