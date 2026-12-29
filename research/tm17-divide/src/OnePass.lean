import ColorCore
/-! R84. The single pass from R82 ColorCore needs only eight complete
rows. No condition on the exit row K. The 16-rule proof up to pass is
adapted from ColorCore.lean (Apache-2.0, attribution in NOTICE). -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.OnePass
open ColorCore
open Split (sweepCost passCost)
variable {k : ℕ}

structure Thin (c : Code) (j : Labels k) (m : Machine k) : Prop where
  ax : act m j.A c.x = some (c.u,true,j.A)
  an : act m j.A (!c.x) = some (c.u,true,j.K)
  iu : act m j.I c.u = some (c.u,true,j.L)
  ineg : act m j.I (!c.u) = some ((!c.u),true,j.A)
  hn : act m j.H (!c.u) = some (c.x,false,j.H)
  hu : act m j.H c.u = some (c.x,false,j.I)
  lx : act m j.L c.x = some ((!c.u),true,j.L)
  ln : act m j.L (!c.x) = some ((!c.g),true,j.F)
  gg : act m j.G c.g = some (c.y,false,j.G)
  gn : act m j.G (!c.g) = some ((!c.x),false,j.H)
  fy : act m j.F c.y = some (c.g,true,j.F)
  fn : act m j.F (!c.y) = some (c.r,false,j.M)
  mg : act m j.M c.g = some ((!c.y),false,j.G)
  mn : act m j.M (!c.g) = some ((!c.g),true,j.B)
  br : act m j.B c.r = some (c.g,true,j.B)
  bn : act m j.B (!c.r) = some ((!c.r),false,j.M)

variable {c : Code} {j : Labels k} {m : Machine k} (w : Thin c j m)
include w

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go m (e+4) (trial c j e t l r) (counter c j 0 e 1 t l r) := by
  let u := rep c.u t ((!c.u)::l)
  let x := (!c.g)::c.u::u
  let y := (!c.y)::(!c.r)::r
  have start := (Go.stepL w.bn (rep c.g (e+1) x) r).plus
    (Go.stepL w.mg (rep c.g e x) ((!c.r)::r))
  have scan := Go.sweepL w.gg e x y
  have last := (Go.stepL w.gn (c.u::u) (rep c.y e y)).plus
    (Go.stepL w.hu u ((!c.x)::rep c.y e y))
  exact ((start.plus scan).plus last).time (by omega)

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go m (b+s+2) (back c j a b s t l r) (counter c j a b (s+1) t l r) := by
  let x := rep c.u (t+1) ((!c.u)::l)
  let y := (!c.y)::rep c.r a ((!c.r)::r)
  have g := Go.sweepL w.gg b ((!c.g)::rep (!c.u) s x) y
  have shift := Go.stepL w.gn (rep (!c.u) s x) (rep c.y b y)
  have h := Go.sweepL w.hn s x ((!c.x)::rep c.y b y)
  have finish := Go.stepL w.hu (rep c.u t ((!c.u)::l))
    (rep c.x s ((!c.x)::rep c.y b y))
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go m (2*(s+b)+7) (counter c j a (b+1) s (t+1) l r)
      (counter c j (a+1) b (s+1) t l r) := by
  let x := rep c.u (t+1) ((!c.u)::l)
  let u := rep c.r a ((!c.r)::r)
  let y := (!c.y)::u
  let v := (!c.g)::rep (!c.u) s x
  have first := Go.stepR w.iu (rep c.u t ((!c.u)::l))
    (rep c.x s ((!c.x)::rep c.y (b+1) y))
  have scan := Go.sweepR w.lx s x ((!c.x)::rep c.y (b+1) y)
  have shift := Go.stepR w.ln (rep (!c.u) s x) (rep c.y (b+1) y)
  have advance := Go.sweepR w.fy (b+1) v y
  have bridge := (Go.stepL w.fn (rep c.g (b+1) v) u).plus
    (Go.stepL w.mg (rep c.g b v) (c.r::u))
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep w (a+1) b s t l r)).time (by omega)


theorem wrap (a s t : ℕ) (l r : Bits) :
    Go m (2*(s+a)+9) (counter c j a 0 s (t+1) l r)
      (counter c j 0 a (s+1) t l r) := by
  let x := rep c.u (t+1) ((!c.u)::l)
  let v := rep (!c.u) s x
  let u := rep c.r a ((!c.r)::r)
  let y := (!c.x)::(!c.y)::u
  have first := Go.stepR w.iu (rep c.u t ((!c.u)::l)) (rep c.x s y)
  have scan := Go.sweepR w.lx s x y
  have shift := (((Go.stepR w.ln v ((!c.y)::u)).plus
    (Go.stepL w.fn ((!c.g)::v) u)).plus
    (Go.stepR w.mn v (c.r::u))).plus
    (Go.stepR w.br ((!c.g)::v) u)
  have advance := Go.sweepR w.br a (c.g::(!c.g)::v) ((!c.r)::r)
  rw [rep_push] at advance
  have bridge := (Go.stepL w.bn (rep c.g (a+1) ((!c.g)::v)) r).plus
    (Go.stepL w.mg (rep c.g a ((!c.g)::v)) ((!c.r)::r))
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep w 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Go m (sweepCost e i) (counter c j 0 e 1 (t+i) l r)
      (counter c j (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
  induction i generalizing t with
  | zero =>
    rw [Nat.zero_mod,Nat.sub_zero]
    rfl
  | succ i ih =>
    rw [sweepCost, show t+(i+1)=t+1+i by omega,←Nat.mod_add_mod i (e+1) 1]
    have h := ih (t+1)
    have bound := Nat.mod_lt i (by omega : 0<e+1)
    by_cases edge : i%(e+1)=e
    · rw [ite_eq_left edge,edge,Nat.mod_self,Nat.sub_zero]
      rw [edge,Nat.sub_self] at h
      exact h.plus (wrap w e (i+1) t l r)
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment w _ _ _ _ l r)

theorem pass (e t : ℕ) (l r : Bits) :
    Go m (passCost e t) (trial c j e t l r)
      (counter c j (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count w e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial w e t l r).plus h

def cost (e t : ℕ) := passCost e t+(t+3)

def probe (c : Code) (j : Labels k) (a b t : ℕ) (l r : Bits) : Tape k :=
  R j.K (rep c.u (t+2) ((!c.u)::l))
    (rep c.y b ((!c.y)::rep c.r a ((!c.r)::r)))

theorem finish (a b t : ℕ) (l r : Bits) :
    Go m (t+3) (counter c j a b (t+1) 0 l r) (probe c j a b t l r) := by
  let z := rep c.y b ((!c.y)::rep c.r a ((!c.r)::r))
  have start := Go.stepR w.ineg l (rep c.x (t+1) ((!c.x)::z))
  have scan := Go.sweepR w.ax (t+1) ((!c.u)::l) ((!c.x)::z)
  have stop := Go.stepR w.an (rep c.u (t+1) ((!c.u)::l)) z
  exact ((start.plus scan).plus stop).time (by omega)

theorem runToK (e t : ℕ) (l r : Bits) :
    Go m (cost e t) (trial c j e t l r)
      (probe c j (t%(e+1)) (e-t%(e+1)) t l r) :=
  (pass w e t l r).plus (finish w _ _ _ _ _)

end TM17.OnePass
#print axioms TM17.OnePass.runToK
