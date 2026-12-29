import ForkReject
/-! A second form of the counter checks only parity.
For odd q this gives a positive marker on q+2. The composite return
then increments the left field and leaves the right field at q+1. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace TM17.Fork
open Split (mark testTime trialCost)
variable {k : ℕ} {j : Labels k} {m : Machine k} (w : Rules j m)
variable {p q : ℕ}
include w

theorem extendSide (hq : 3≤q) (l r : Bits) :
    Go m 18 (gate j q 0 l (false::false::false::r))
      (QueueColor.counter code j.u 0 1 2 (q-2) l (false::r)) := by
  let z := l
  let x := one (q-3) (false::z)
  let t := false::false::r
  have d := Go.stepR w.d0 (one 4 x) (false::t)
  have c := Go.stepL w.c0 (false::one 4 x) t
  have u := Go.stepL w.mg (one 4 x) (true::t)
  have g := Go.stepL w.gn (one 3 x) (true::true::t)
  have h := Go.stepL w.hu (one 2 x) (true::true::true::t)
  have i := Go.stepR w.iu (true::x) (false::true::true::true::t)
  have a := Go.stepR w.lx (one 2 x) (true::true::true::t)
  have b := Go.stepR w.ln (false::one 2 x) (true::true::t)
  let y := true::false::one 2 x
  have f := Go.stepL w.fn y (true::t)
  have v := Go.stepR w.mn (false::one 2 x) (true::true::t)
  have a1 := Go.stepR w.br y (true::t)
  have a2 := Go.stepR w.br (false::y) t
  have ans := ((((((((((d.plus c).plus u).plus g).plus h).plus i).plus a).plus b).plus f).plus v).plus a1).plus a2
  have step1 := Go.stepL w.bn (false::false::y) (false::r)
  have step2 := Go.stepL w.eg (false::y) t
  have step3 := Go.stepL w.gg y (true::t)
  have step4 := Go.stepL w.gn (false::one 2 x) (false::true::t)
  have step5 := Go.stepL w.hn (one 2 x) (true::false::true::t)
  have step6 := Go.stepL w.hu (true::x) (false::true::false::true::t)
  have out := (((((ans.plus step1).plus step2).plus step3).plus step4).plus step5).plus step6
  unfold gate QueueColor.counter
  rw [show q-0+1=q-3+4 by omega,show q-2=q-3+1 by omega]
  exact out

theorem extend (p : ℕ) (hq : 3≤q) (l r : Bits) :
    Go m 18 (right j p q 0 l (false::false::r))
      (QueueColor.counter code j.u 0 1 2 (q-2) (one (p+1) (false::false::l)) (false::r)) :=
  extendSide w hq (one (p+1) (false::false::l)) r

def parityCost : ℕ → ℕ
  | 0 => 0
  | i+1 => parityCost i + if i%2=1 then 2*(i+2+1)+9 else 2*(i+2+0)+7

theorem parity (i t : ℕ) (l r : Bits) :
    Go m (parityCost i)
      (QueueColor.counter code j.u 0 1 2 (t+i) l r)
      (QueueColor.counter code j.u (i%2) (1-i%2) (i+2) t l r) := by
  induction i generalizing t with
  | zero => rfl
  | succ i ih =>
    rw [parityCost,show t+(i+1)=t+1+i by omega]
    have g := ih (t+1)
    by_cases eq : i%2=1
    · rw [eq] at g
      rw [ite_eq_left eq,show (i+1)%2=0 by omega]
      exact g.plus (QueueColor.wrap w.toRules 1 (i+2) t l r)
    rw [show i%2=0 by omega] at g
    rw [ite_eq_right eq,show (i+1)%2=1 by omega]
    exact g.plus (QueueColor.increment w.toRules 0 0 (i+2) t l r)

def shortCost (q : ℕ) := 18+parityCost (q-2)+(q+3)

theorem shortSide (hq : 3≤q) (odd : q%2=1) (l r : Bits) :
    Go m (shortCost q) (gate j q 0 l (false::false::false::r))
      (gate j (q+2) 1 l (false::r)) := by
  let z := l
  have a := parity w (q-2) 0 z (false::r)
  rw [Nat.zero_add,show (q-2)%2=1 by omega,show q-2+2=q by omega] at a
  have g := QueueColor.found w.toRules 1 q z (false::r)
  rw [show 1+q+1=q+2 by omega] at g
  exact ((extendSide w hq l r).plus a).plus g

theorem shortTest (p : ℕ) (hq : 3≤q) (odd : q%2=1) (l r : Bits) :
    Go m (shortCost q) (right j p q 0 l (false::false::r))
      (right j p (q+2) 1 l r) :=
  shortSide w hq odd (one (p+1) (false::false::l)) r

def successCost (p q : ℕ) :=
  testTime p+(q+2)+testTime q+(shortCost q)+(1+(q+2)+6)+(2*p+9)

theorem promote (p : ℕ) (hq : 3≤q) (odd : q%2=1) (l r : Bits) :
    Go m (shortCost q+(1+(q+2)+6)+(2*p+9))
      (right j p q 0 l (false::false::r)) (pair j (p+1) (q+1) l r) := by
  have g := shortTest w p hq odd l r
  have a := across w p (a:=1) (q:=q+2) (by omega) (by omega) l r
  exact (g.plus a).plus (roll w p (q:=q+2) (by omega) l r)

theorem success (hp : p.Prime) (hq : q.Prime) (h : 3≤q) (l r : Bits) :
    Go m (successCost p q)
      (pair j p q l (false::false::r)) (pair j (p+1) (q+1) l r) := by
  have odd := hq.eq_two_or_odd.resolve_left (by omega)
  exact ((accepted w hp hq l (false::false::r)).plus (promote w p h odd l r)).time
    (by unfold successCost;omega)

end TM17.Fork
#print axioms TM17.Fork.shortTest
#print axioms TM17.Fork.promote
#print axioms TM17.Fork.success
