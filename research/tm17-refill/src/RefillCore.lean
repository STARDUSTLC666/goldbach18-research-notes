import SplitJoin
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and uses a new J1 and Q0. O0 is the only free
control parameter. See RefillRise for two choices of O0.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Refill
open Split (trial counter back sweepCost passCost trialCost Marker hit mark testTime)
/-- K0 now joins both parts into an uninterrupted string of n+1 ones. -/
def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (one (n+1-a) (false::l)) (one a (false::r))
abbrev Slot := Option (Move 17)
variable (o0 : Slot)

def table : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (false,false,9),some (true,false,2))
  | 3 => (some (false,true,14),some (true,false,2))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,true,9),some (true,true,16))
  | 10 => (some (true,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (o0,some (true,true,10))
  | 15 => (some (true,false,1),some (false,true,15))
  | _ => (some (true,false,15),some (true,true,15))

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go (table o0) (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  have start : Go (table o0) 2 (trial e t l r)
      (L 6 (zero e (one (t+2) (false::l))) (false::false::r)) := rfl
  have scan := Go.sweepL (show act (table o0) 6 false=some (true,false,6) from rfl)
    e (one (t+2) (false::l)) (false::false::r)
  have last : Go (table o0) 2 (L 6 (one (t+2) (false::l)) (one e (false::false::r)))
      (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go (table o0) (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have g := Go.sweepL (show act (table o0) 6 false=some (true,false,6) from rfl)
    b (true::zero s x) y
  have shift : Go (table o0) 1 (L 6 (true::zero s x) (one b y))
      (L 7 (zero s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act (table o0) 7 false=some (true,false,7) from rfl)
    s x (false::one b y)
  have finish : Go (table o0) 1 (L 7 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go (table o0) (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have first : Go (table o0) 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act (table o0) 11 true=some (false,true,11) from rfl)
    s x (false::one (b+1) y)
  have shift : Go (table o0) 1 (R 11 (zero s x) (false::one (b+1) y))
      (R 5 (true::zero s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act (table o0) 5 true=some (false,true,5) from rfl)
    (b+1) (true::zero s x) y
  have bridge : Go (table o0) 2 (R 5 (zero (b+1) (true::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o0 (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go (table o0) (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::false::one a (false::r)
  have first : Go (table o0) 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act (table o0) 11 true=some (false,true,11) from rfl)
    s x y
  have shift : Go (table o0) 4 (R 11 (zero s x) y)
      (R 1 (false::true::zero s x) (one a (false::r))) := rfl
  have advance := Go.sweepR (show act (table o0) 1 true=some (false,true,1) from rfl)
    a (false::true::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go (table o0) 2 (R 1 (zero (a+1) (true::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o0 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Go (table o0) (sweepCost e i) (counter 0 e 1 (t+i) l r)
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
      exact h.plus (wrap o0 e (i+1) t l r)
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment o0 _ _ _ _ l r)

theorem pass (e t : ℕ) (l r : Bits) :
    Go (table o0) (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count o0 e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial o0 e t l r).plus h

theorem found (a s : ℕ) (l r : Bits) :
    Go (table o0) (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::false::one a (false::r)
  have start : Go (table o0) 1 (counter a 0 s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o0) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  have stop : Go (table o0) 2 (R 0 (one s (false::l)) y)
      (R 3 (one (s+2) (false::l)) (one a (false::r))) := rfl
  unfold gate
  rw [show a+s+1+1-a=s+2 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go (table o0) (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := false::one a (false::r)
  let y := false::one (b+1) tail
  have start : Go (table o0) 1 (counter a (b+1) s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o0) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  let x := one (s+2) (false::l)
  have bridge : Go (table o0) 2 (R 0 (one s (false::l)) y)
      (R 13 x (one b tail)) := rfl
  have first := Go.sweepR (show act (table o0) 13 true=some (false,true,13) from rfl)
    b x tail
  have shift : Go (table o0) 1 (R 13 (zero b x) tail)
      (R 1 (zero (b+1) x) (one a (false::r))) := rfl
  have last := Go.sweepR (show act (table o0) 1 true=some (false,true,1) from rfl)
    a (zero (b+1) x) (false::r)
  unfold zero at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Go (table o0) (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass o0 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found o0 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,past⟩,h.plus out⟩
  | succ e ih =>
    have h := pass o0 (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found o0 (e+1) (t+1) l r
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
      have move := retry o0 (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩


theorem check {n : ℕ} (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go (table o0) (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials o0 (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

theorem primeTest {n : ℕ} (hp : n.Prime) (l r : Bits) :
    Go (table o0) (testTime n) (trial (n-2) 0 l r)
      (R 3 (one (n+1) (false::l)) (false::r)) := by
  obtain ⟨g,h⟩ := check o0 hp.two_le l r
  rw [g.zero.mpr hp] at h
  exact h

end TM17.Refill
#print axioms TM17.Refill.trials
#print axioms TM17.Refill.check
#print axioms TM17.Refill.primeTest
