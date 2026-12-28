import Shift44
import Drift64
/-! Rigidity of the two-symbol operation in the R44 controller.
The original R44 arithmetic and pairing proofs are imported unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 6200000
set_option maxRecDepth 13000
namespace Goldbach18.Route68
open Clean44 Cross49 Patch60
variable {k : ℕ} {M : Machine k} {x y z : Tape k} {a : Move k}
def width (x : Tape k) := x.left.length+x.right.length

lemma wide (h : Run M x y) : width x ≤ width y := by
  obtain ⟨n,p⟩ := h
  induction n generalizing y with
  | zero => cases Option.some.inj p; exact le_rfl
  | succ n ih =>
    change (iterate M x n).bind (finiteStep M)=some y at p
    obtain ⟨v,f,g⟩ := Option.bind_eq_some_iff.mp p
    obtain ⟨⟨w,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
    apply le_trans (ih f)
    cases d <;> simp [width,moveTape] <;> omega

lemma peel {n : ℕ} (g : Go M n x y) (f : act M x.s x.here=some a)
    (ne : x≠y) : ∃ j, n=j+1 ∧ Go M j (moveTape x a) y := by
  cases n with
  | zero => exact (ne (Option.some.inj g)).elim
  | succ n =>
    refine ⟨n,rfl,?_⟩
    have p : iterate M x (n+1) = iterate M (moveTape x a) n := by
      clear g
      induction n with
      | zero =>
        change (act M x.s x.here).map (moveTape x)=_
        rw [f];rfl
      | succ n ih =>
        change (iterate M x (n+1)).bind (finiteStep M)=(iterate M (moveTape x a) n).bind _
        rw [ih]
    exact p.symm.trans g

lemma push (g : Run M x y) (f : act M x.s x.here=some a) (ne : x≠y) :
    Run M (moveTape x a) y := by
  obtain ⟨_,g⟩ := g
  obtain ⟨j,_,u⟩ := peel g f ne
  exact ⟨j,u⟩

/-- Only the 31 fixed entries and one exact three-cell test.
The fields are names of roles. Distinctness is a conclusion. -/
structure Wires (M : Machine k) where
  qA : Fin k
  qB : Fin k
  z : Fin k
  u : Fin k
  w : Fin k
  qF : Fin k
  qG : Fin k
  qH : Fin k
  qI : Fin k
  y : Fin k
  qK : Fin k
  qL : Fin k
  qM : Fin k
  qN : Fin k
  qO : Fin k
  qX : Fin k
  v : Fin k
  cA0 : act M qA false=some (true,true,qA)
  cA1 : act M qA true=some (true,true,qK)
  cB0 : act M qB false=some (false,false,qM)
  cB1 : act M qB true=some (false,true,qB)
  zback : act M z false=some (false,false,qX)
  zleft : act M z true=some (true,false,z)
  u1 : act M u true=some (false,true,v)
  w1 : act M w true=some (false,false,y)
  cF0 : act M qF false=some (false,true,qF)
  cF1 : act M qF true=some (true,false,qM)
  cG0 : act M qG false=some (false,false,qG)
  cG1 : act M qG true=some (true,false,qH)
  cH0 : act M qH false=some (false,false,qH)
  cH1 : act M qH true=some (false,false,qI)
  cI0 : act M qI false=some (false,true,qA)
  cI1 : act M qI true=some (true,true,qL)
  y0 : act M y false=some (true,false,qX)
  y1 : act M y true=some (true,false,y)
  cK0 : act M qK false=some (true,true,qN)
  cK1 : act M qK true=some (true,true,qX)
  cL0 : act M qL false=some (false,true,qL)
  cL1 : act M qL true=some (true,true,qF)
  cM0 : act M qM false=some (true,false,qG)
  cN0 : act M qN false=some (false,true,qN)
  cN1 : act M qN true=some (false,true,qB)
  o0 : act M qO false=some (false,true,u)
  cO1 : act M qO true=some (true,true,qM)
  cX0 : act M qX false=some (false,true,qO)
  xleft : act M qX true=some (true,false,z)
  v0 : act M v false=some (true,false,w)
  v1 : act M v true=some (true,true,v)
  test : Run M (R qM [] [true,true,true]) (R qB [false,true] [true])

def wires (c : Shift M) : Wires M where
  qA := c.qA
  qB := c.qB
  z := c.z
  u := c.u
  w := c.w
  qF := c.qF
  qG := c.qG
  qH := c.qH
  qI := c.qI
  y := c.y
  qK := c.qK
  qL := c.qL
  qM := c.qM
  qN := c.qN
  qO := c.qO
  qX := c.qX
  v := c.v
  cA0 := c.cA0
  cA1 := c.cA1
  cB0 := c.cB0
  cB1 := c.cB1
  zback := c.zback
  zleft := c.zleft
  u1 := c.u1
  w1 := c.w1
  cF0 := c.cF0
  cF1 := c.cF1
  cG0 := c.cG0
  cG1 := c.cG1
  cH0 := c.cH0
  cH1 := c.cH1
  cI0 := c.cI0
  cI1 := c.cI1
  y0 := c.y0
  y1 := c.y1
  cK0 := c.cK0
  cK1 := c.cK1
  cL0 := c.cL0
  cL1 := c.cL1
  cM0 := c.cM0
  cN0 := c.cN0
  cN1 := c.cN1
  o0 := c.o0
  cO1 := c.cO1
  cX0 := c.cX0
  xleft := c.xleft
  v0 := c.v0
  v1 := c.v1
  test := c.join [] [true]

variable (c : Wires M)
abbrev src := R c.qM [] [true,true,true]
abbrev dst := R c.qB [false,true] [true]
lemma leftBad (w : Bool) (s : Fin k) (m : act M c.qM true=some (w,false,s)) : False := by
  have g := push (c.test) m (by intro e; have d := congrArg Tape.left e; contradiction)
  exact (by decide : ¬3≤2) (wide g)

lemma bounce (m : act M c.qM true=some (true,true,c.qF)) : False := by
  classical
  have path : Run M (src c) (dst c) := c.test
  let n := Nat.find path
  have h : Go M n (src c) (dst c) := Nat.find_spec path
  obtain ⟨j,a,p⟩ := peel h m (by intro e; have d := congrArg Tape.left e; contradiction)
  obtain ⟨i,b,q⟩ := peel p c.cF1 (by intro e; have d : (1:ℕ)=2 := congrArg (fun t => t.left.length) e; contradiction)
  have v : n ≤ i := Nat.find_min' path q
  omega

lemma nd (f : ℕ) {x y : Tape k} (a : x.left.length=f) (b : y.left.length=2)
    (d : f≠2) : x≠y := by
  intro e
  exact d (a.symm.trans (e ▸ b))

lemma neqQ : c.v ≠ c.qB := by
  intro h
  have g := c.v1
  rw [h,c.cB1] at g
  exact Bool.false_ne_true (congrArg Prod.fst (Option.some.inj g))

lemma neqL : c.qL ≠ c.qB := by
  intro h
  have g := c.cL1
  rw [h,c.cB1] at g
  exact Bool.false_ne_true (congrArg Prod.fst (Option.some.inj g))
-- exhaustive
lemma no0A (h : act M c.qM true=some (false,true,c.qA)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cA1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cK1 (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0B (h : act M c.qM true=some (false,true,c.qB)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cB1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cB1 (by intro e; exact (by decide : ([false,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0C (h : act M c.qM true=some (false,true,c.z)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.zleft (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.zback (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0D (h : act M c.qM true=some (false,true,c.u)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.u1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.v1 (by intro e; exact (by decide : ([false,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0E (h : act M c.qM true=some (false,true,c.w)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.w1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.y0 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0F (h : act M c.qM true=some (false,true,c.qF)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cF1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cM0 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0G (h : act M c.qM true=some (false,true,c.qG)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cG1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cH0 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0H (h : act M c.qM true=some (false,true,c.qH)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cH1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cI0 (nd 0 rfl rfl (by decide))
  have p4 := push p3 c.cA0 (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.cA1 (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p5)

lemma no0I (h : act M c.qM true=some (false,true,c.qI)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cI1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cL1 (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0J (h : act M c.qM true=some (false,true,c.y)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.y1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.y0 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0K (h : act M c.qM true=some (false,true,c.qK)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cK1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.xleft (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  have p4 := push p3 c.zleft (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.zback (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p5)

lemma no0L (h : act M c.qM true=some (false,true,c.qL)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cL1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cF1 (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  have p4 := push p3 h (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.cL1 (by intro e; exact (by decide : ([false,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p5)

lemma no0M (h : act M c.qM true=some (false,true,c.qM)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 h (nd 1 rfl rfl (by decide))
  have p3 := push p2 h (by intro e; exact (by decide : ([false,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0N (h : act M c.qM true=some (false,true,c.qN)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cN1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cB1 (by intro e; exact (by decide : ([false,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0O (h : act M c.qM true=some (false,true,c.qO)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cO1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 h (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0P (h : act M c.qM true=some (false,true,c.qX)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.xleft (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.zback (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no0Q (h : act M c.qM true=some (false,true,c.v)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.v1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.v1 (by intro e; exact (by decide : ([true,false] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1A (h : act M c.qM true=some (true,true,c.qA)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cA1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cK1 (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1C (h : act M c.qM true=some (true,true,c.z)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.zleft (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.zleft (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1D (h : act M c.qM true=some (true,true,c.u)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.u1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.v1 (by intro e; exact neqQ c (congrArg Tape.s e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1E (h : act M c.qM true=some (true,true,c.w)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.w1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.y1 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1G (h : act M c.qM true=some (true,true,c.qG)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cG1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cH1 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1H (h : act M c.qM true=some (true,true,c.qH)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cH1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cI1 (nd 0 rfl rfl (by decide))
  have p4 := push p3 c.cL0 (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.cL1 (by intro e; exact neqL c (congrArg Tape.s e))
  exact (by decide : ¬3≤2) (wide p5)

lemma no1I (h : act M c.qM true=some (true,true,c.qI)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cI1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cL1 (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1J (h : act M c.qM true=some (true,true,c.y)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.y1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.y1 (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1K (h : act M c.qM true=some (true,true,c.qK)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cK1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.xleft (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  have p4 := push p3 c.zleft (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.zleft (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p5)

lemma no1L (h : act M c.qM true=some (true,true,c.qL)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cL1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.cF1 (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  have p4 := push p3 h (nd 1 rfl rfl (by decide))
  have p5 := push p4 c.cL1 (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p5)

lemma no1M (h : act M c.qM true=some (true,true,c.qM)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 h (nd 1 rfl rfl (by decide))
  have p3 := push p2 h (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1O (h : act M c.qM true=some (true,true,c.qO)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.cO1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 h (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1P (h : act M c.qM true=some (true,true,c.qX)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.xleft (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.zleft (nd 0 rfl rfl (by decide))
  exact (by decide : ¬3≤2) (wide p3)

lemma no1Q (h : act M c.qM true=some (true,true,c.v)) : False := by
  have p0 := c.test
  have p1 := push p0 h (nd 0 rfl rfl (by decide))
  have p2 := push p1 c.v1 (nd 1 rfl rfl (by decide))
  have p3 := push p2 c.v1 (by intro e; exact (by decide : ([true,true] : Bits)≠[false,true]) (congrArg Tape.left e))
  exact (by decide : ¬3≤2) (wide p3)


def roles : List (Fin k) := [c.qA,c.qB,c.z,c.u,c.w,c.qF,c.qG,c.qH,c.qI,c.y,c.qK,c.qL,c.qM,c.qN,c.qO,c.qX,c.v]

lemma compareAct {s t : Fin k} {b : Bool} {u v : Move k}
    (a : act M s b=some u) (f : act M t b=some v) (eq : s=t) : u=v := by
  subst t
  exact Option.some.inj (a.symm.trans f)

theorem distinct : (roles c).Nodup := by
  have hAB : c.qA ≠ c.qB := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cB0 e))
  have hAC : c.qA ≠ c.z := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.zback e))
  have hAD : c.qA ≠ c.u := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA1 c.u1 e))
  have hAE : c.qA ≠ c.w := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA1 c.w1 e))
  have hAF : c.qA ≠ c.qF := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cF0 e))
  have hAG : c.qA ≠ c.qG := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cG0 e))
  have hAH : c.qA ≠ c.qH := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cH0 e))
  have hAI : c.qA ≠ c.qI := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cI0 e))
  have hAJ : c.qA ≠ c.y := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cA0 c.y0 e))
  have hAL : c.qA ≠ c.qL := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cL0 e))
  have hAM : c.qA ≠ c.qM := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cA0 c.cM0 e))
  have hAN : c.qA ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cN0 e))
  have hAO : c.qA ≠ c.qO := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.o0 e))
  have hAP : c.qA ≠ c.qX := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cA0 c.cX0 e))
  have hAQ : c.qA ≠ c.v := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cA0 c.v0 e))
  have hBC : c.qB ≠ c.z := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB1 c.zleft e))
  have hBE : c.qB ≠ c.w := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cB1 c.w1 e))
  have hBF : c.qB ≠ c.qF := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.cF0 e))
  have hBG : c.qB ≠ c.qG := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB1 c.cG1 e))
  have hBH : c.qB ≠ c.qH := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cB1 c.cH1 e))
  have hBI : c.qB ≠ c.qI := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.cI0 e))
  have hBJ : c.qB ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB0 c.y0 e))
  have hBK : c.qB ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB0 c.cK0 e))
  have hBL : c.qB ≠ c.qL := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.cL0 e))
  have hBM : c.qB ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB0 c.cM0 e))
  have hBN : c.qB ≠ c.qN := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.cN0 e))
  have hBO : c.qB ≠ c.qO := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.o0 e))
  have hBP : c.qB ≠ c.qX := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cB0 c.cX0 e))
  have hBQ : c.qB ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cB0 c.v0 e))
  have hCD : c.z ≠ c.u := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.zleft c.u1 e))
  have hCE : c.z ≠ c.w := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.zleft c.w1 e))
  have hCF : c.z ≠ c.qF := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.cF0 e))
  have hCH : c.z ≠ c.qH := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.zleft c.cH1 e))
  have hCI : c.z ≠ c.qI := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.cI0 e))
  have hCJ : c.z ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.zback c.y0 e))
  have hCK : c.z ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.zback c.cK0 e))
  have hCL : c.z ≠ c.qL := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.cL0 e))
  have hCM : c.z ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.zback c.cM0 e))
  have hCN : c.z ≠ c.qN := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.cN0 e))
  have hCO : c.z ≠ c.qO := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.o0 e))
  have hCP : c.z ≠ c.qX := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.zback c.cX0 e))
  have hCQ : c.z ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.zback c.v0 e))
  have hDE : c.u ≠ c.w := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.u1 c.w1 e))
  have hDF : c.u ≠ c.qF := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cF1 e))
  have hDG : c.u ≠ c.qG := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cG1 e))
  have hDH : c.u ≠ c.qH := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.u1 c.cH1 e))
  have hDI : c.u ≠ c.qI := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cI1 e))
  have hDJ : c.u ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.y1 e))
  have hDK : c.u ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cK1 e))
  have hDL : c.u ≠ c.qL := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cL1 e))
  have hDN : c.u ≠ c.qN := fun e => (hBQ ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.u1 c.cN1 e))
  have hDO : c.u ≠ c.qO := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.cO1 e))
  have hDP : c.u ≠ c.qX := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.xleft e))
  have hDQ : c.u ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.u1 c.v1 e))
  have hEF : c.w ≠ c.qF := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cF1 e))
  have hEG : c.w ≠ c.qG := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cG1 e))
  have hEI : c.w ≠ c.qI := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cI1 e))
  have hEJ : c.w ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.y1 e))
  have hEK : c.w ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cK1 e))
  have hEL : c.w ≠ c.qL := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cL1 e))
  have hEN : c.w ≠ c.qN := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.w1 c.cN1 e))
  have hEO : c.w ≠ c.qO := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.cO1 e))
  have hEP : c.w ≠ c.qX := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.xleft e))
  have hEQ : c.w ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.w1 c.v1 e))
  have hFG : c.qF ≠ c.qG := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cF0 c.cG0 e))
  have hFH : c.qF ≠ c.qH := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cF0 c.cH0 e))
  have hFI : c.qF ≠ c.qI := fun e => (hAF ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.cF0 c.cI0 e))
  have hFJ : c.qF ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cF0 c.y0 e))
  have hFK : c.qF ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cF0 c.cK0 e))
  have hFL : c.qF ≠ c.qL := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cF1 c.cL1 e))
  have hFM : c.qF ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cF0 c.cM0 e))
  have hFN : c.qF ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cF1 c.cN1 e))
  have hFO : c.qF ≠ c.qO := fun e => (hDF ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.cF0 c.o0 e))
  have hFP : c.qF ≠ c.qX := fun e => (hFO) (congrArg (fun x => x.2.2) (compareAct c.cF0 c.cX0 e))
  have hFQ : c.qF ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cF0 c.v0 e))
  have hGH : c.qG ≠ c.qH := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cG1 c.cH1 e))
  have hGI : c.qG ≠ c.qI := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cG0 c.cI0 e))
  have hGJ : c.qG ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cG0 c.y0 e))
  have hGK : c.qG ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cG0 c.cK0 e))
  have hGL : c.qG ≠ c.qL := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cG0 c.cL0 e))
  have hGM : c.qG ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cG0 c.cM0 e))
  have hGN : c.qG ≠ c.qN := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cG0 c.cN0 e))
  have hGO : c.qG ≠ c.qO := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cG0 c.o0 e))
  have hGP : c.qG ≠ c.qX := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cG0 c.cX0 e))
  have hGQ : c.qG ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cG0 c.v0 e))
  have hHI : c.qH ≠ c.qI := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cH0 c.cI0 e))
  have hHJ : c.qH ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cH0 c.y0 e))
  have hHK : c.qH ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cH0 c.cK0 e))
  have hHL : c.qH ≠ c.qL := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cH0 c.cL0 e))
  have hHM : c.qH ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cH0 c.cM0 e))
  have hHN : c.qH ≠ c.qN := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cH0 c.cN0 e))
  have hHO : c.qH ≠ c.qO := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cH0 c.o0 e))
  have hHP : c.qH ≠ c.qX := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.cH0 c.cX0 e))
  have hHQ : c.qH ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cH0 c.v0 e))
  have hIJ : c.qI ≠ c.y := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cI0 c.y0 e))
  have hIK : c.qI ≠ c.qK := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cI0 c.cK0 e))
  have hIL : c.qI ≠ c.qL := fun e => (hAL) (congrArg (fun x => x.2.2) (compareAct c.cI0 c.cL0 e))
  have hIM : c.qI ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cI0 c.cM0 e))
  have hIN : c.qI ≠ c.qN := fun e => (hAN) (congrArg (fun x => x.2.2) (compareAct c.cI0 c.cN0 e))
  have hIO : c.qI ≠ c.qO := fun e => (hAD) (congrArg (fun x => x.2.2) (compareAct c.cI0 c.o0 e))
  have hIP : c.qI ≠ c.qX := fun e => (hAO) (congrArg (fun x => x.2.2) (compareAct c.cI0 c.cX0 e))
  have hIQ : c.qI ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cI0 c.v0 e))
  have hJK : c.y ≠ c.qK := fun e => (by decide : false≠true) (congrArg (fun x => x.2.1) (compareAct c.y0 c.cK0 e))
  have hJL : c.y ≠ c.qL := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.y0 c.cL0 e))
  have hJM : c.y ≠ c.qM := fun e => (hGP ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.y0 c.cM0 e))
  have hJN : c.y ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.y0 c.cN0 e))
  have hJO : c.y ≠ c.qO := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.y0 c.o0 e))
  have hJP : c.y ≠ c.qX := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.y0 c.cX0 e))
  have hJQ : c.y ≠ c.v := fun e => (hEP ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.y0 c.v0 e))
  have hKL : c.qK ≠ c.qL := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cK0 c.cL0 e))
  have hKM : c.qK ≠ c.qM := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cK0 c.cM0 e))
  have hKN : c.qK ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cK0 c.cN0 e))
  have hKO : c.qK ≠ c.qO := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cK0 c.o0 e))
  have hKP : c.qK ≠ c.qX := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cK0 c.cX0 e))
  have hKQ : c.qK ≠ c.v := fun e => (by decide : true≠false) (congrArg (fun x => x.2.1) (compareAct c.cK0 c.v0 e))
  have hLM : c.qL ≠ c.qM := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cL0 c.cM0 e))
  have hLN : c.qL ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cL1 c.cN1 e))
  have hLO : c.qL ≠ c.qO := fun e => (hDL ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.cL0 c.o0 e))
  have hLP : c.qL ≠ c.qX := fun e => (hLO) (congrArg (fun x => x.2.2) (compareAct c.cL0 c.cX0 e))
  have hLQ : c.qL ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cL0 c.v0 e))
  have hMN : c.qM ≠ c.qN := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cM0 c.cN0 e))
  have hMO : c.qM ≠ c.qO := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cM0 c.o0 e))
  have hMP : c.qM ≠ c.qX := fun e => (by decide : true≠false) (congrArg Prod.fst (compareAct c.cM0 c.cX0 e))
  have hMQ : c.qM ≠ c.v := fun e => (hEG ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.cM0 c.v0 e))
  have hNO : c.qN ≠ c.qO := fun e => (hDN ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.cN0 c.o0 e))
  have hNP : c.qN ≠ c.qX := fun e => (hNO) (congrArg (fun x => x.2.2) (compareAct c.cN0 c.cX0 e))
  have hNQ : c.qN ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cN0 c.v0 e))
  have hOP : c.qO ≠ c.qX := fun e => (hDO) (congrArg (fun x => x.2.2) (compareAct c.o0 c.cX0 e))
  have hOQ : c.qO ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.o0 c.v0 e))
  have hPQ : c.qX ≠ c.v := fun e => (by decide : false≠true) (congrArg Prod.fst (compareAct c.cX0 c.v0 e))
  have hAK : c.qA ≠ c.qK := fun e => (hAN) (congrArg (fun x => x.2.2) (compareAct c.cA0 c.cK0 e))
  have hBD : c.qB ≠ c.u := fun e => (hBQ) (congrArg (fun x => x.2.2) (compareAct c.cB1 c.u1 e))
  have hCG : c.z ≠ c.qG := fun e => (hGP ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.zback c.cG0 e))
  have hEH : c.w ≠ c.qH := fun e => (hIJ ∘ Eq.symm) (congrArg (fun x => x.2.2) (compareAct c.w1 c.cH1 e))

  have hDM : c.u ≠ c.qM := fun e => no0Q c (e ▸ c.u1)
  have hEM : c.w ≠ c.qM := fun e => leftBad c false c.y (e ▸ c.w1)
  simp only [roles,List.nodup_cons,List.mem_cons,List.not_mem_nil,not_false_eq_true,
    List.nodup_nil,not_or,←ne_eq]
  repeat' first | constructor | assumption

end Goldbach18.Route68
#print axioms Goldbach18.Route68.distinct
