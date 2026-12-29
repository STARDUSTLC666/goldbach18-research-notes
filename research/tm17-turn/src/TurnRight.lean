import TurnCore
/-!
For the original Turn table we can drop one leading zero at a trial.
This permits nested right-hand trials while separating all earlier
left words from the active tape. Derived from TurnCore.lean.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 4000
namespace TM17.Turn.Keep
open Split (mark Marker testTime)

def node (n w : ℕ) (l r : Bits) := trial n l (one w (false::r))
def base (p q : ℕ) (l r : Bits) := node p (q+1) l r
def border (p : ℕ) (l : Bits) := one (p+1) (false::l)
def acc (p q : ℕ) (l r : Bits) := gate q 0 (border p l) (false::false::r)

variable {p q n : ℕ}

theorem first (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go table (probe p q) (base p q l r) (trial q (border p l) r) := by
  have t := (test hp.two_le l (one (q+1) (false::r))).2
  rw [(test hp.two_le l r).1.zero.mpr hp] at t
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::border p l
  have st : Go table 7 (gate p 0 l (one (e+2+1) (false::r)))
      (R 1 x (one (e+1) (false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::r)
  exact (t.plus st).plus scan

theorem second (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (both p q) (base p q l (false::false::r)) (acc p q l r) := by
  have t := (test hq.two_le (border p l) (false::false::r)).2
  rw [(test hq.two_le l r).1.zero.mpr hq] at t
  exact (first hp hq.two_le l _).plus t

theorem link (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go table (q+7) (acc p q l r)
      (gate (p+q) (q-1) l (one 3 (false::r))) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := false::border p l
  let y := false::one 3 (false::r)
  have g : Go table 5 (acc p (e+2) l r) (L 16 (one (e+1) x) y) := rfl
  have scan := Go.sweepL (show act table 16 true=some (true,false,16) from rfl)
    (e+1) x y
  have post : Go table 3 (L 16 x (one (e+1) y))
      (gate (p+(e+2)) (e+1) l (one 3 (false::r))) := by
    unfold gate
    rw [show p+(e+2)-(e+1)=p+1 by omega]
    rfl
  exact ((g.plus scan).plus post).time (by omega)

theorem raiseRow (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go table (liftCost p q) (base p q l (false::false::r)) (base (p+q-1) 3 l r) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  exact ((second hp hq l r).plus (link p hq2 l r)).plus
    (turn _ _ (by omega) (by omega) (by omega) _ _)


def span (x : Tape 17) := x.left.length + x.right.length
def addLeft (x : Tape 17) (l : Bits) := {x with left := x.left ++ l}
def coast (l r : Bits) : Tape 17 := ⟨5,l,false,r⟩

theorem size (b : Bool) (k : ℕ) (l : Bits) : (rep b k l).length=k+l.length := by
  induction k with
  | zero => simp [rep]
  | succ k ih => rw [rep_succ,List.length_cons,ih];omega

theorem spanNode (n w : ℕ) (l r : Bits) :
    span (node n w l r)=n-1+3+l.length+w+1+r.length := by
  change (zero (n-1) (true::true::false::l)).length+(one w (false::r)).length=_
  rw [size,size]
  simp only [List.length_cons]
  omega

theorem padded (n w : ℕ) (l u r : Bits) (hr : AllZero r) :
    view (addLeft (node n w l []) u)=view (addLeft (node n w l r) u) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one w [false])[j]?.getD false=(one w (false::r))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      rw [read_rep,read_rep,allZero_cons hr,allZero_cons allZero_nil]

def good (n w : ℕ) : Prop := 3≤n ∧ (n+w)%2=1 ∧ (w=0 → ¬n.Prime)

inductive Zone : Tape 17 → Prop
  | trial {n w : ℕ} (l : Bits) (h : good n w) : Zone (node n w l [])
  | drift (l : Bits) : Zone (coast l [])

theorem next {x : Tape 17} (hx : Zone x) :
    ∃ a y t, (∀ u, view (addLeft x u)=view (addLeft a u)) ∧ span a=span y ∧
      0<t ∧ Go table t a y ∧ Zone y := by
  cases hx with
  | drift l =>
    refine ⟨coast l [false],coast (false::l) [],1,?_,rfl,by decide,rfl,.drift _⟩
    intro u
    refine Prod.ext rfl ?_
    funext i
    cases i with
    | negSucc j => rfl
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact (allZero_cons allZero_nil j).symm
  | @trial n w l h =>
    obtain ⟨hn,par,cond⟩ := h
    by_cases hp : n.Prime
    · have odd : n%2=1 := by
        by_contra bad
        exact (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero (by omega))
      have nonzero : w≠0 := fun e => cond e hp
      by_cases small : w=2
      · subst w
        let v := true::true::false::one (n+1) (false::l)
        have h := (test hp.two_le l [true,true,false]).2
        rw [(test hp.two_le l []).1.zero.mpr hp] at h
        have endStep : Go table 5 (gate n 0 l [true,true,false]) (coast v []) := rfl
        refine ⟨node n 2 l [],coast v [],_,fun _ => rfl,?_,?_,h.plus endStep,.drift _⟩
        · rw [spanNode]
          change _=(true::true::false::one (n+1) (false::l)).length+0
          simp only [List.length_cons,List.length_nil,size]
          omega
        · omega
      obtain ⟨q,rfl,hq⟩ : ∃ q,w=q+1 ∧ 3≤q := ⟨w-1,by omega,by omega⟩
      by_cases hqP : q.Prime
      · refine ⟨node n (q+1) l [false,false],node (n+q-1) 4 l [],_,
          fun u => padded _ _ _ u _ (allZero_cons (allZero_cons allZero_nil)),?_,?_,
          raiseRow hp hqP l [],.trial _ ?_⟩
        · rw [spanNode,spanNode]
          simp only [List.length_cons,List.length_nil]
          omega
        · unfold liftCost;omega
        · unfold good;omega
      refine ⟨node n (q+1) l [false],node q 0 (border n l) [],_,
        fun u => padded _ _ _ u _ (allZero_cons allZero_nil),?_,?_,
        first hp (by omega : 2≤q) l [false],.trial _ ?_⟩
      · rw [spanNode,spanNode]
        simp only [border,size,List.length_cons,List.length_nil]
        omega
      · unfold probe;omega
      · exact ⟨hq,by omega,fun _ => hqP⟩
    · have large : n≥4 := by
        have h : n≠3 := fun h => hp (h.symm ▸ (by decide : Nat.Prime 3))
        omega
      obtain ⟨m,g⟩ := test (show 2≤n by omega) l (one w [false])
      have nz : mark n≠0 := fun e => hp (m.zero.mp e)
      have e := turn n (mark n) hn (by omega) (by have := m.proper; omega) l (one w [false])
      refine ⟨node n w l [],node (n-1) (w+1) l [],_,fun _ => rfl,?_,?_,g.plus e,.trial _ ?_⟩
      · rw [spanNode,spanNode];omega
      · unfold turnCost;omega
      · unfold good; omega

end TM17.Turn.Keep
#print axioms TM17.Turn.Keep.next
