import DualLine
/-!
Adapted from STARDUSTLC666's Dual17 and skayla2007's construction,
developed with OpenAI Codex, in CGandGameEngineLearner/goldbach-proofs
(Apache-2.0), revision 72da4dbca55f66fa6244700cfb5bf848726a9e13.
The two-cell decrement changes C0 and Q0. The trial code is instantiated
again for the new machine, using Dual17's costs and tape definitions.
-/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Stride
open Dual (Slot trial counter back sweepCost passCost gate hit trialCost Marker
  mark testTime rejectTime accepted rejected midZ homeZ pairZ firstWord signalZ)

/-- C0 writes one new symbol and Q0 writes the second, before returning to B.
The choice of J0 is irrelevant up to the first success. -/
def board (o : Slot) : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (true,false,16),some (false,true,2))
  | 3 => (some (false,true,14),some (true,false,15))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (o,some (true,true,16))
  | 10 => (some (true,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (false,true,9),some (true,true,12))
  | 15 => (some (false,false,3),some (true,false,15))
  | _ => (some (true,false,1),some (true,true,2))

variable (o : Slot)

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go (board o) (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  have start : Go (board o) 2 (trial e t l r)
      (L 6 (zero e (one (t+2) (false::l))) (false::false::r)) := rfl
  have scan := Go.sweepL (show act (board o) 6 false=some (true,false,6) from rfl)
    e (one (t+2) (false::l)) (false::false::r)
  have last : Go (board o) 2 (L 6 (one (t+2) (false::l)) (one e (false::false::r)))
      (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go (board o) (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have g := Go.sweepL (show act (board o) 6 false=some (true,false,6) from rfl)
    b (true::zero s x) y
  have shift : Go (board o) 1 (L 6 (true::zero s x) (one b y))
      (L 7 (zero s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act (board o) 7 false=some (true,false,7) from rfl)
    s x (false::one b y)
  have finish : Go (board o) 1 (L 7 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go (board o) (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have first : Go (board o) 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act (board o) 11 true=some (false,true,11) from rfl)
    s x (false::one (b+1) y)
  have shift : Go (board o) 1 (R 11 (zero s x) (false::one (b+1) y))
      (R 5 (true::zero s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act (board o) 5 true=some (false,true,5) from rfl)
    (b+1) (true::zero s x) y
  have bridge : Go (board o) 2 (R 5 (zero (b+1) (true::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go (board o) (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::false::one a (false::r)
  have first : Go (board o) 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act (board o) 11 true=some (false,true,11) from rfl)
    s x y
  have shift : Go (board o) 4 (R 11 (zero s x) y)
      (R 1 (false::true::zero s x) (one a (false::r))) := rfl
  have advance := Go.sweepR (show act (board o) 1 true=some (false,true,1) from rfl)
    a (false::true::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go (board o) 2 (R 1 (zero (a+1) (true::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Go (board o) (sweepCost e i) (counter 0 e 1 (t+i) l r)
      (counter (i%(e+1)) (e-i%(e+1)) (i+1) t l r) := by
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
      exact h.plus (wrap o e (i+1) t l r)
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment o _ _ _ _ l r)

theorem pass (e t : ℕ) (l r : Bits) :
    Go (board o) (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count o e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial o e t l r).plus h

theorem found (a s : ℕ) (l r : Bits) :
    Go (board o) (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::false::one a (false::r)
  have start : Go (board o) 1 (counter a 0 s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (board o) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  have stop : Go (board o) 2 (R 0 (one s (false::l)) y)
      (R 3 (one (s+2) (false::l)) (one a (false::r))) := rfl
  unfold gate
  rw [show a+s+1-a+1=s+2 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go (board o) (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := false::one a (false::r)
  let y := false::one (b+1) tail
  have start : Go (board o) 1 (counter a (b+1) s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (board o) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  let x := one (s+2) (false::l)
  have bridge : Go (board o) 2 (R 0 (one s (false::l)) y)
      (R 13 x (one b tail)) := rfl
  have first := Go.sweepR (show act (board o) 13 true=some (false,true,13) from rfl)
    b x tail
  have shift : Go (board o) 1 (R 13 (zero b x) tail)
      (R 1 (zero (b+1) x) (one a (false::r))) := rfl
  have last := Go.sweepR (show act (board o) 1 true=some (false,true,1) from rfl)
    a (zero (b+1) x) (false::r)
  unfold zero at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Go (board o) (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass o 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found o 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,past⟩,h.plus out⟩
  | succ e ih =>
    have h := pass o (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found o (e+1) (t+1) l r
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
      have move := retry o (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩

variable {p q n : ℕ}

theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go (board o) (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials o (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

theorem primeTest (hp : n.Prime) (l r : Bits) :
    Go (board o) (testTime n) (trial (n-2) 0 l r) (accepted n l r) := by
  obtain ⟨h,g⟩ := test o hp.two_le l r
  rw [h.zero.mpr hp] at g
  exact g

theorem compositeTest (hn : 2≤n) (bad : ¬n.Prime) (l r : Bits) :
    Go (board o) (rejectTime n) (trial (n-2) 0 l r) (rejected n l r) := by
  obtain ⟨h,g⟩ := test o hn l r
  have ne : mark n≠0 := fun z => bad (h.zero.mp z)
  have small := h.proper
  have shift : Go (board o) 1 (gate n (mark n) l r)
      (L 15 (one (n-mark n+1) (false::l)) (one (mark n) (false::r))) := by
    obtain ⟨a,eq⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
    rw [eq]
    rfl
  have sweep := Go.sweepL (show act (board o) 15 true=some (true,false,15) from rfl)
    (n-mark n+1) (false::l) (one (mark n) (false::r))
  unfold one at sweep
  rw [rep_add, show n-mark n+1+mark n=n+1 by omega] at sweep
  exact ((g.plus shift).plus sweep).time (by unfold rejectTime;omega)

theorem leftTest (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go (board o) (testTime p) (pairZ p q l r) (midZ p q l r) := by
  have h := primeTest o hp (false::false::l) (one (q+1) (false::false::r))
  have := hp.two_le
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

theorem leftFail (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go (board o) (rejectTime p) (pairZ p q l r) (homeZ p q l r) := by
  have h := compositeTest o hp bad (false::false::l) (one (q+1) (false::false::r))
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

/-- D0 O1 M1 B1^(q−1) enters at divisor q−1, including q=2. -/
theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (board o) (q+2) (midZ p q l r) (trial (q-2) 0 (firstWord p l) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go (board o) 3 (midZ p (e+2) l r)
      (R 1 x (one (e+1) (false::false::r))) := rfl
  have scan := Go.sweepR (show act (board o) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::false::r)
  exact (start.plus scan).time (by omega)

/-- D0 after a successful right trial reaches the free slot J0. -/
theorem rightTest (p : ℕ) (hq : q.Prime) (l r : Bits) :
    Go (board o) (q+2+testTime q+2) (midZ p q l r) (signalZ p q l r) := by
  have finish : Go (board o) 2 (accepted q (firstWord p l) (false::r))
      (signalZ p q l r) := rfl
  exact ((rightEntry o p hq.two_le l r).plus
    (primeTest o hq (firstWord p l) (false::r))).plus finish

/-- P0 D1 followed by P1^p returns to the left failure path.
Here Q is the old R. The separator must stay blank. -/
theorem rightFail (p : ℕ) (hq : 2≤q) (bad : ¬q.Prime) (l r : Bits) :
    Go (board o) (q+2+rejectTime q+(p+2)) (midZ p q l r) (homeZ p q l r) := by
  let y := false::one (q+1) (false::false::r)
  have bridge : Go (board o) 2 (rejected q (firstWord p l) (false::r))
      (L 15 (one p (false::false::false::l)) (true::y)) := rfl
  have sweep := Go.sweepL (show act (board o) 15 true=some (true,false,15) from rfl)
    p (false::false::false::l) (true::y)
  rw [rep_push] at sweep
  have path := (rightEntry o p hq l r).plus
    (compositeTest o hq bad (firstWord p l) (false::r))
  exact (path.plus (bridge.plus sweep)).time (by omega)

end TM17.Stride
#print axioms TM17.Stride.trials
#print axioms TM17.Stride.rightTest
#print axioms TM17.Stride.rightFail
