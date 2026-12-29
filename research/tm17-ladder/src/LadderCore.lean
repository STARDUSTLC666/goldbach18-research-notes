import SplitJoin
/-!
Adapted from AscentCore and CascadeCore by STARDUSTLC666 (Apache-2.0).
See NOTICE for the earlier work of skayla2007 with OpenAI Codex and
Google DeepMind Cryptids. The count run now consists of ones. M checks
the preceding bit on each wrap, which adds two moves and distinguishes
a short right run in the controller. O reading zero is undefined.
-/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Ladder
open Split (hit Marker mark)
def board : Machine 17
  | 0 => (some (true,false,15),some (true,true,0))
  | 1 => (some (false,false,12),some (true,true,1))
  | 2 => (some (false,true,14),some (true,false,0))
  | 3 => (some (false,true,16),some (true,true,0))
  | 4 => (some (true,true,10),some (true,true,4))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (false,false,7),some (false,false,6))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,4),some (true,true,11))
  | 9 => (some (false,true,16),some (true,false,9))
  | 10 => (some (false,true,13),some (true,true,3))
  | 11 => (some (false,true,5),some (false,true,11))
  | 12 => (some (true,false,2),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,1))
  | 14 => (none,some (false,true,1))
  | 15 => (some (true,false,4),some (false,false,9))
  | _ => (some (true,false,1),some (true,true,14))

def sweepCost (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sweepCost e i + if i%(e+1)=e then 2*(i+1+e)+11
      else 2*(i+1+(e-i%(e+1)-1))+7

def passCost (e t : ℕ) : ℕ := e+4+sweepCost e t

def trialCost : ℕ → ℕ → ℕ
  | 0,t => passCost 0 t+(t+4)
  | e+1,t => passCost (e+1) t + if t%(e+2)=e+1 then t+4
      else (e+t+5)+trialCost e (t+1)

def testTime (n : ℕ) := trialCost (n-2) 0

def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (one (e+1) (false::one (t+1) (false::l))) (false::r)

def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 8 (one t (false::l)) (one s (false::zero b (true::one a (false::r))))

theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go board (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  let x := false::one (t+1) (false::l)
  let y := true::false::r
  have start : Go board 2 (trial e t l r) (L 6 (one e x) y) := rfl
  have scan := Go.sweepL (show act board 6 true=some (false,false,6) from rfl) e x y
  have last : Go board 2 (L 6 x (zero e y)) (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 6 (one b (false::zero s (one (t+1) (false::l)))) (true::one a (false::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go board (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := true::one a (false::r)
  have g := Go.sweepL (show act board 6 true=some (false,false,6) from rfl)
    b (false::zero s x) y
  have shift : Go board 1 (L 6 (false::zero s x) (zero b y))
      (L 7 (zero s x) (false::zero b y)) := rfl
  have h := Go.sweepL (show act board 7 false=some (true,false,7) from rfl)
    s x (false::zero b y)
  have finish : Go board 1 (L 7 x (one s (false::zero b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go board (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := true::one a (false::r)
  have first : Go board 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::zero (b+1) y))) := rfl
  have scan := Go.sweepR (show act board 11 true=some (false,true,11) from rfl)
    s x (false::zero (b+1) y)
  have shift : Go board 1 (R 11 (zero s x) (false::zero (b+1) y))
      (R 5 (false::zero s x) (zero (b+1) y)) := rfl
  have advance := Go.sweepR (show act board 5 false=some (true,true,5) from rfl)
    (b+1) (false::zero s x) y
  have bridge : Go board 2 (R 5 (one (b+1) (false::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) (hs : 1≤s) :
    Go board (2*(s+a)+11)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::true::one a (false::r)
  have first : Go board 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act board 11 true=some (false,true,11) from rfl)
    s x y
  have shift : Go board 6 (R 11 (zero s x) y)
      (R 1 (true::false::zero s x) (one a (false::r))) := by
    obtain ⟨i,rfl⟩ : ∃ i,s=i+1 := ⟨s-1,by omega⟩
    rfl
  have advance := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    a (true::false::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go board 2 (R 1 (one (a+1) (false::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Go board (sweepCost e i) (counter 0 e 1 (t+i) l r)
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
      exact h.plus (wrap e (i+1) t l r (by omega))
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment _ _ _ _ l r)

theorem pass (e t : ℕ) (l r : Bits) :
    Go board (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial e t l r).plus h

def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (one (n-a+1) (false::l)) (one a (false::r))

theorem found (a s : ℕ) (l r : Bits) :
    Go board (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::true::one a (false::r)
  have start : Go board 1 (counter a 0 s 0 l r)
      (R 4 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act board 4 true=some (true,true,4) from rfl)
    s (false::l) y
  have stop : Go board 2 (R 4 (one s (false::l)) y)
      (R 3 (one (s+2) (false::l)) (one a (false::r))) := rfl
  unfold gate
  rw [show a+s+1-a+1=s+2 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go board (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := true::one a (false::r)
  let y := false::zero (b+1) tail
  have start : Go board 1 (counter a (b+1) s 0 l r)
      (R 4 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act board 4 true=some (true,true,4) from rfl)
    s (false::l) y
  let x := false::one (s+1) (false::l)
  have bridge : Go board 2 (R 4 (one s (false::l)) y)
      (R 13 x (zero b tail)) := rfl
  have first := Go.sweepR (show act board 13 false=some (true,true,13) from rfl)
    b x tail
  have shift : Go board 1 (R 13 (one b x) tail)
      (R 1 (one (b+1) x) (one a (false::r))) := rfl
  have last := Go.sweepR (show act board 1 true=some (true,true,1) from rfl)
    a (one (b+1) x) (false::r)
  unfold one at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Go board (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,past⟩,h.plus out⟩
  | succ e ih =>
    have h := pass (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found (e+1) (t+1) l r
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
      have move := retry (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩

variable {n p q : ℕ}
theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go board (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

/-- Test just an initial interval of divisors. -/
theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go board (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,by intros; omega⟩,h.plus out⟩
  | succ e ih =>
    have h := pass (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found (e+1) (t+1) l r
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
      have move := retry (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,⟨mark.1,mark.2.1.trans (Nat.le_succ _),ext⟩,(h.plus (move.plus rest)).time (by omega)⟩

end TM17.Ladder
#print axioms TM17.Ladder.test
#print axioms TM17.Ladder.bounded
