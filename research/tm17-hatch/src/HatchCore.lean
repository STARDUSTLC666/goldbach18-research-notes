import ColorCore
/-! R89 Hatch17. Adapted from R85 NextCore with a new controller,
color x=true, doubled divider and partial transition at J0.
See NOTICE for upstream contributions and the Apache-2.0 license.
1RK1RA_0LM1RB_1RO1RC_0RP1LD_0LD0LJ_1RF1LM_0LH0LG_1LH1LI_0RA1RL_---1LG_0RN1RD_0RF0RL_0RB1LG_1RN1RB_1LP0RC_0RQ0LE_1RO0LA
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Hatch
open Split (mark Marker testTime trialCost)
def machine : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (some (true,true,14),some (true,true,2))
  | 3 => (some (false,true,15),some (true,false,3))
  | 4 => (some (false,false,3),some (false,false,9))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (false,false,7),some (false,false,6))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (none,some (true,false,6))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,5),some (false,true,11))
  | 12 => (some (false,true,1),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,1))
  | 14 => (some (true,false,15),some (false,true,2))
  | 15 => (some (false,true,16),some (false,false,4))
  | _ => (some (true,true,14),some (false,false,0))
def code : ColorCore.Code := ⟨true,true,true,false,true,true⟩
def labels : ColorCore.Labels 17 := ⟨0,1,3,5,6,7,8,10,11,12,13⟩
theorem rules : ColorCore.Rules code labels machine := by constructor <;> rfl

def gate (n a : ℕ) (l r : Bits) :=
  R (k:=17) 3 (one (n-a+1) (false::l)) (one a (false::r))

def trial (e t : ℕ) (l r : Bits) :=
  R (k:=17) 1 (one (e+1) (false::one (t+1) (false::l))) (false::r)

variable {n p q : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go machine (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) :=
  ColorCore.test rules hn l r

theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go machine (trialCost e t) (trial e t l r) (gate n a l r) :=
  ColorCore.bounded rules e t n eq l r


def frame (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (p-1) (false::true::false::l)) (false::false::one q (false::r))

def point (p q : ℕ) (l r : Bits) : Tape 17 :=
  L 9 (one (p-1) (false::true::false::l)) (false::false::one q (false::r))

def Has (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem halt (q : ℕ) (l r : Bits) : step machine (view (point 1 q l r))=none := rfl

theorem single : ∀ s b, act machine s b=none ↔ s=9 ∧ b=false := by decide +kernel

theorem cancel {b x z : Tape 17} {t : ℕ} (first : Go machine 1 b x) (pos : 0<t)
    (g : Go machine t b z) : Go machine (t-1) x z := by
  have h (u : ℕ) : iterate machine b (1+u)=iterate machine x u := by
    induction u with
    | zero => exact first
    | succ u ih =>
      change (iterate machine b (1+u)).bind _=(iterate machine x u).bind _
      rw [ih]
  unfold Go
  rw [←h,show 1+(t-1)=t by omega]
  exact g


theorem shift {z : Tape 17} {t : ℕ} {l r : Bits} (hp : 2≤p)
    (g : Go machine (t+2) (frame p q l r) z) :
    Go machine (t+1) (point p q l r) z := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+2 := ⟨p-2,by omega⟩
  let x := (frame (k+2) q l r).left
  let y := (frame (k+2) q l r).right
  have h1 : Go machine 1 (frame (k+2) q l r) (L 12 x (false::y)) := rfl
  have h2 : Go machine 1 (L (k:=17) 12 x (false::y)) (L 6 x.tail (true::false::y)) := rfl
  have h3 : Go machine 1 (point (k+2) q l r) (L 6 x.tail (true::false::y)) := rfl
  exact (h3.plus (cancel h2 (by omega) (cancel h1 (by omega) g))).time (by omega)

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go machine (testTime p-1) (point p q l r)
      (gate p (mark p) l (false::one q (false::r))) := by
  have g := (test hp l (false::one q (false::r))).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  have low : 2≤testTime p := by
    unfold testTime
    cases p-2 <;> rw [trialCost] <;> unfold Split.passCost <;> omega
  apply (shift (t:=testTime p-2) hp _).time (by omega)
  rw [show testTime p-2+2=testTime p by omega]
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go machine (q+4) (gate p 0 l (false::one q (false::r)))
      (trial (q-2) 0 (one (p+1) (false::l)) r) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::true::false::one (p+1) (false::l)
  have start : Go machine 6 (gate p 0 l (false::one (e+2) (false::r)))
      (R 1 (true::x) (one e (false::r))) := rfl
  have sweep := Go.sweepR (show act machine 1 true=some (true,true,1) from rfl)
    e (true::x) (false::r)
  rw [rep_push] at sweep
  exact (start.plus sweep).time (by omega)

def bothTime (p q : ℕ) := testTime p-1+(q+4)+testTime q

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r)
      (gate q (mark q) (one (p+1) (false::l)) r) := by
  have g := left hp.two_le q l r
  rw [(test hp.two_le l r).1.zero.mpr hp] at g
  exact (g.plus (rightEntry p hq l r)).plus (test hq _ _).2

def dock (l r : Bits) : Tape 17 := R 3 l (false::r)
def record (p q : ℕ) (l : Bits) :=
  one (q+1) (false::one (p+1) (false::l))

theorem success (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go machine (bothTime p q) (point p q l r) (dock (record p q l) r) := by
  have g := right hp hq.two_le l r
  rw [(test hq.two_le l r).1.zero.mpr hq] at g
  exact g

end TM17.Hatch
#print axioms TM17.Hatch.single
#print axioms TM17.Hatch.halt
#print axioms TM17.Hatch.left
#print axioms TM17.Hatch.success
