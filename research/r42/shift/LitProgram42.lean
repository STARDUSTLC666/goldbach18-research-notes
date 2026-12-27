import Local41
import Family41
import SeedBase42
/-! Lift any successful finite computation of the 19 role labels through
a Shift. This requires no distinctness assumption on the labels. -/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace Goldbach18.Mirror41.Shift.Lit
variable {k : ℕ} {M : Machine k} (s : Shift M)
abbrev Cell := Option (Move 19)

def program (u w : Cell) : Machine 19 := fun q =>
  match q.val with
  | 15 => (u,some (false,true,16))
  | 17 => (w,some (false,false,18))
  | _ => machine false false 0 q

def label (q : Fin 19) : Fin k :=
  match q.val with
  | 0 => s.qA | 1 => s.qM | 2 => s.qG | 3 => s.qH | 4 => s.qI | 5 => s.qL
  | 6 => s.qF | 7 => s.qB | 8 => s.qK | 9 => s.qN | 10 => s.qX | 11 => s.z
  | 12 => s.qO | 13 => s.qY | 14 => s.qC | 15 => s.u | 16 => s.v | 17 => s.w
  | _ => s.y

def agrees (q : Fin 19) (b : Bool) : Cell → Prop
  | none => True
  | some (a,d,r) => act M (label s q) b=some (a,d,label s r)

def obeys (P : Machine 19) := ∀ q b, agrees s q b (act P q b)

theorem valid (hi : s.bi=false) (hj : s.bj=false) {u w : Cell}
    (a : agrees s 15 false u) (b : agrees s 17 false w) :
    obeys s (program u w) := by
  intro q h
  fin_cases q <;> cases h
  · have v := s.cA0;rw [hi] at v;exact v
  · have v := s.cA1;rw [hi] at v;exact v
  · have v := s.cM0;rw [hj] at v;exact v
  · exact s.cM1
  · have v := s.cG0;rw [hj] at v;exact v
  · have v := s.cG1;rw [hi] at v;exact v
  · have v := s.cH0;rw [hi] at v;exact v
  · have v := s.cH1;rw [hi] at v;exact v
  · exact s.cI0
  · exact s.cI1
  · have v := s.cL0;rw [hi] at v;exact v
  · have v := s.cL1;rw [hi] at v;exact v
  · have v := s.cF0;rw [hj] at v;exact v
  · have v := s.cF1;rw [hj] at v;exact v
  · exact s.cB0
  · exact s.cB1
  · have v := s.cK0;rw [hj] at v;exact v
  · have v := s.cK1;rw [hj] at v;exact v
  · have v := s.cN0;rw [hj] at v;exact v
  · have v := s.cN1;rw [hj] at v;exact v
  · exact s.cX0
  · exact s.xleft
  · exact s.zback
  · exact s.zleft
  · exact s.o0
  · exact s.cO1
  · exact s.cY0
  · exact s.cY1
  · exact trivial
  · exact s.cC1
  · exact a
  · exact s.u1
  · exact s.v0
  · exact s.v1
  · exact b
  · exact s.w1
  · exact s.y0
  · exact s.y1

def decoded (x : Tape 19) : Config k := view ⟨label s x.s,x.left,x.here,x.right⟩

variable {s} {P : Machine 19} {x y : Tape 19}

theorem correct_step (o : obeys s P) (a : finiteStep P x=some y) :
    step M (decoded s x)=some (decoded s y) := by
  have b := o x.s x.here
  change (act P x.s x.here).map (moveTape x)=some y at a
  cases h : act P x.s x.here with
  | none => rw [h] at a;contradiction
  | some q =>
    obtain ⟨w,d,r⟩ := q
    rw [h] at a b
    change act M (label s x.s) x.here = some (w,d,label s r) at b
    change some (moveTape x (w,d,r))=some y at a
    have v := Option.some.inj a
    subst y
    let z : Tape k := ⟨label s x.s,x.left,x.here,x.right⟩
    have e : finiteStep M z=some (moveTape z (w,d,label s r)) := by
      change (act M (label s x.s) x.here).map (moveTape z)=_
      rw [b];rfl
    have c := iterate_sound (M:=M) (n:=1) (x:=z) e
    cases d <;> exact c
end Goldbach18.Mirror41.Shift.Lit
#print axioms Goldbach18.Mirror41.Shift.Lit.valid
#print axioms Goldbach18.Mirror41.Shift.Lit.correct_step
