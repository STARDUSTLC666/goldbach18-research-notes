import FlowEdge58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


open Flow36

lemma first_inner (l r : Tape) (u s a b : ℕ) (i : ℕ) (w : i<moves u s a b) :
    -(u:ℤ)<shift (inner l r u s a b) i := by
  induction u generalizing s a b i with
  | zero => rw [moves] at w;omega
  | succ u ih =>
    cases b with
    | zero =>
      have y := earlyWrap l r u s a
      let t := 2*s+2*a+9
      rw [show 1+(s+(1+(1+(1+(a+1+(1+(1+(a+(1+(s+1))))))))))=t by unfold t;omega] at y
      by_cases c : i<t
      · have := y.2.2 i c;omega
      rw [moves] at w
      have v := ih (s+1) 0 a (i-t) (by unfold t at *;omega)
      rw [show i=t+(i-t) by omega,shift_add,y.1,y.2.1];omega
    | succ b =>
      have y := earlyAdvance l r u s a b
      let t := 2*s+2*b+7
      rw [show 1+(s+(1+(b+1+(1+(1+(b+(1+(s+1))))))))=t by unfold t;omega] at y
      by_cases c : i<t
      · have := y.2.2 i c;omega
      rw [moves] at w
      have v := ih (s+1) (a+1) b (i-t) (by unfold t at *;omega)
      rw [show i=t+(i-t) by omega,shift_add,y.1,y.2.1];omega

lemma lead_blank (l r : Tape) (t b : ℕ) :
    journal (trial l r t (b+1)) (-(t:ℤ)-b-4) (b+4+moves t 1 0 b)=[] := by
  have y := Head.left (Motion.initialLeft l r t b)
  apply absent
  intro i g
  by_cases c : i<b+4
  · have := Contact36.bound (trial l r t (b+1)) i;omega
  have := first_inner l r t 1 0 b (i-(b+4)) (by omega)
  rw [show i=b+4+(i-(b+4)) by omega,shift_add,y.net,y.reach];omega

def repetitions (n : ℕ) := List.replicate n ((.I,false) : Token)

theorem west_trial (l r : Tape) (t b : ℕ) (g : 0<b) :
    journal (trial l r t b) (-(t:ℤ)-b-3) (laps t b) =
      repetitions (b-Rotor34.exit t b) := by
  induction b generalizing t with
  | zero => omega
  | succ d ih =>
    obtain ⟨h,e,z⟩ := inner_uniform t 1 0 d
    have y := (Head.left (Motion.initialLeft l r t d)).next (z l r)
    rw [laps,show -(t:ℤ)-↑(d+1:ℕ)-3= -(t:ℤ)-d-4 by omega,
      split_run y,lead_blank,List.nil_append,show -(t:ℤ)-d-4-(-↑(d+4:ℕ)+ -↑t)=0 by omega,
      Rotor34.exit]
    split
    · rename_i ok
      rw [ok] at e ⊢
      have v := Head.doneTrace l r t h
      rw [outbound (by omega) (show shift (inner l r 0 (t+1) h 0) (t+4)=↑(t+4:ℕ) by
        rw [show t+4=1+(t+1+(1+1)) by omega,v.net];omega),show d+1-d=1 by omega]
      rfl
    rename_i bad
    obtain ⟨b,hb⟩ : ∃ b,rotate t 0 d=b+1 := ⟨rotate t 0 d-1,by omega⟩
    rw [hb] at e ⊢
    have w := Head.failTrace l r t h b
    rw [show h+(b+1)=d by omega] at w
    rw [show t+d+4=1+(t+1+(1+(1+(b+(1+h)))) ) by omega,
      split_run w,outbound (by omega) (w.net.trans (by omega)),
      show (0:ℤ)-((t:ℤ)+h+b+5)= -↑(t+1:ℕ)-d-3 by omega,ih (t+1) (by omega)]
    have v : Rotor34.exit (t+1) d ≤ d := by
      have f : ∀ t d, Rotor34.exit t d ≤ d := by
        intro t d
        induction d generalizing t with
        | zero => rw [Rotor34.exit]
        | succ d z => rw [Rotor34.exit];split <;> have := z (t+1) <;> omega
      exact f _ _
    rw [show d+1-Rotor34.exit (t+1) d=d-Rotor34.exit (t+1) d+1 by omega,
      repetitions,repetitions,List.replicate_succ]
    rfl

def visits (p : ℕ) := p-1-Contact36.cut p

theorem west_entry (g : 2 ≤ p) (q : ℕ) :
    journal (pair p q) (-1) (Flow36.cost p) = repetitions (visits p) := by
  have y := Head.right (Motion.initialRight [false] (rtape q) g)
  rw [at_pair] at y
  rw [Flow36.cost,split_run y,low_empty y (by omega),List.nil_append,
    show (-1:ℤ)-↑(p+1:ℕ)= -(0:ℤ)-↑(p-1:ℕ)-3 by omega]
  exact west_trial [false] (rtape q) 0 (p-1) (by omega)

end New18.Room.Flow58
#print axioms New18.Room.Flow58.west_entry
#print axioms New18.Room.Flow58.first_inner
#print axioms New18.Room.Flow58.west_trial
