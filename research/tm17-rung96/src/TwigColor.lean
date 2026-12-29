import SplitJoin
/-!
R82 generalizes BeaconCore.lean, itself adapted from SplitBase, SplitTrial
and SplitJoin. See NOTICE for the contributions from skayla2007 and Google
DeepMind Cryptids. The six symbols can be chosen independently. Only the
22 listed rules are used. Modified from QueueColor. The transition on
M and !g can use N instead of B, because it is followed by a known r.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.TwigColor
open Split (sweepCost passCost trialCost hit Marker mark testTime)

structure Code where
  u : Bool
  r : Bool
  x : Bool
  y : Bool
  g : Bool
  z : Bool

structure Labels (k : ℕ) where
  A : Fin k
  B : Fin k
  D : Fin k
  F : Fin k
  G : Fin k
  H : Fin k
  I : Fin k
  K : Fin k
  L : Fin k
  M : Fin k
  E : Fin k
  N : Fin k
  W : Fin k
variable {k : ℕ}

structure Rules (c : Code) (j : Labels k) (m : Machine k) : Prop where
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
  mn : act m j.M (!c.g) = some ((!c.g),true,j.W)
  wr : act m j.W c.r = some (c.g,true,j.B)
  br : act m j.B c.r = some (c.g,true,j.B)
  bn : act m j.B (!c.r) = some ((!c.r),false,j.E)
  eg : act m j.E c.g = some ((!c.y),false,j.G)
  ky : act m j.K c.y = some ((!c.g),true,j.N)
  kn : act m j.K (!c.y) = some (c.z,true,j.D)
  ny : act m j.N c.y = some (c.g,true,j.N)
  nn : act m j.N (!c.y) = some (c.g,true,j.B)

def trial (c : Code) (j : Labels k) (e t : ℕ) (l r : Bits) : Tape k :=
  R j.B (rep c.g (e+1) ((!c.g)::rep c.u (t+1) ((!c.u)::l))) ((!c.r)::r)

def counter (c : Code) (j : Labels k) (a b s t : ℕ) (l r : Bits) : Tape k :=
  L j.I (rep c.u t ((!c.u)::l))
    (rep c.x s ((!c.x)::rep c.y b ((!c.y)::rep c.r a ((!c.r)::r))))

def back (c : Code) (j : Labels k) (a b s t : ℕ) (l r : Bits) : Tape k :=
  L j.G (rep c.g b ((!c.g)::rep (!c.u) s (rep c.u (t+1) ((!c.u)::l))))
    ((!c.y)::rep c.r a ((!c.r)::r))

def gate (c : Code) (j : Labels k) (n a : ℕ) (l r : Bits) : Tape k :=
  R j.D (c.z::rep c.u (n-a) ((!c.u)::l)) (rep c.r a ((!c.r)::r))

variable {c : Code} {j : Labels k} {m : Machine k} (w : Rules c j m)
include w

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go m (e+4) (trial c j e t l r) (counter c j 0 e 1 t l r) := by
  let u := rep c.u t ((!c.u)::l)
  let x := (!c.g)::c.u::u
  let y := (!c.y)::(!c.r)::r
  have start := (Go.stepL w.bn (rep c.g (e+1) x) r).plus
    (Go.stepL w.eg (rep c.g e x) ((!c.r)::r))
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
    (Go.stepR w.wr ((!c.g)::v) u)
  have advance := Go.sweepR w.br a (c.g::(!c.g)::v) ((!c.r)::r)
  rw [rep_push] at advance
  have bridge := (Go.stepL w.bn (rep c.g (a+1) ((!c.g)::v)) r).plus
    (Go.stepL w.eg (rep c.g a ((!c.g)::v)) ((!c.r)::r))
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

theorem found (a s : ℕ) (l r : Bits) :
    Go m (s+3) (counter c j a 0 s 0 l r) (gate c j (a+s+1) a l r) := by
  let x := rep c.u s ((!c.u)::l)
  let u := rep c.r a ((!c.r)::r)
  let y := (!c.x)::(!c.y)::u
  have start := Go.stepR w.ineg l (rep c.x s y)
  have scan := Go.sweepR w.ax s ((!c.u)::l) y
  have stop := (Go.stepR w.an x ((!c.y)::u)).plus (Go.stepR w.kn (c.u::x) u)
  unfold gate
  rw [show a+s+1-a=s+1 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go m (a+b+s+4) (counter c j a (b+1) s 0 l r) (trial c j (a+b) s l r) := by
  let u := rep c.r a ((!c.r)::r)
  let tail := (!c.y)::u
  let y := (!c.x)::rep c.y (b+1) tail
  have start := Go.stepR w.ineg l (rep c.x s y)
  have scan := Go.sweepR w.ax s ((!c.u)::l) y
  let v := rep c.u (s+1) ((!c.u)::l)
  let x := (!c.g)::v
  have bridge := (Go.stepR w.an (rep c.u s ((!c.u)::l)) (rep c.y (b+1) tail)).plus
    (Go.stepR w.ky v (rep c.y b tail))
  have first := Go.sweepR w.ny b x tail
  have shift := Go.stepR w.nn (rep c.g b x) u
  have last := Go.sweepR w.br a (rep c.g (b+1) x) ((!c.r)::r)
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Go m (trialCost e t) (trial c j e t l r) (gate c j n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass w 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found w 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,past⟩,h.plus out⟩
  | succ e ih =>
    have h := pass w (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found w (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=n by omega] at out
      have dvd : e+2 ∣ n := by rw [←eq]; exact (hit _ _).mpr edge
      exact ⟨e+1,⟨dvd,by omega,past⟩,h.plus out⟩
    · rw [ite_eq_right edge]
      have past' : ∀ d, e+1<d → d<n → ¬d ∣ n := by
        intro d gt lt
        by_cases same : d=e+2
        · rw [same,←eq,hit]
          exact edge
        exact past d (by omega) lt
      obtain ⟨a,mark,rest⟩ := ih (t+1) (by omega) past'
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry w (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩

variable {n p q : ℕ}
theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go m (testTime n) (trial c j (n-2) 0 l r) (gate c j n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials w (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

/-- Test just an initial interval of divisors. -/
theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go m (trialCost e t) (trial c j e t l r) (gate c j n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass w 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found w 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,by intros; omega⟩,h.plus out⟩
  | succ e ih =>
    have h := pass w (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found w (e+1) (t+1) l r
      rw [show e+1+(t+1)+1=n by omega] at out
      have dvd : e+2 ∣ n := by rw [←eq]; exact (hit _ _).mpr edge
      exact ⟨e+1,⟨dvd,by omega,by intros; omega⟩,h.plus out⟩
    · rw [ite_eq_right edge]
      obtain ⟨a,mark,rest⟩ := ih (t+1) (by omega)
      have ext : ∀ d, a+1<d → d≤e+2 → ¬d ∣ n := by
        intro d h1 h2
        by_cases same : d=e+2
        · rw [same,←eq,hit]
          exact edge
        exact mark.2.2 d h1 (by omega)
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry w (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,⟨mark.1,mark.2.1.trans (Nat.le_succ _),ext⟩,(h.plus (move.plus rest)).time (by omega)⟩

end TM17.TwigColor
#print axioms TM17.TwigColor.test
#print axioms TM17.TwigColor.bounded
