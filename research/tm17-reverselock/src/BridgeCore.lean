import SplitJoin
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked from SplitBase,
SplitTrial and SplitJoin for a 17-state sparse representation on a blank
zero tape. Adapted from Relay17 by STARDUSTLC666. Q0 launches a trial,
Q1 launches a ten-move reset. Two versions share the trial core.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Bridge
open Split (sweepCost passCost trialCost hit Marker mark testTime)
abbrev Hole := Option (Move 17)

inductive Slots where
  | basic (c1 d0 e1 j0 j1 : Hole)
  | reverse (c1 j1 p0 p1 : Hole)

def table (o : Slots) : Machine 17
  | 0 => (some (false,true,10),some (false,true,0))
  | 1 => (some (false,true,1),some (true,false,12))
  | 2 =>
    match o with
    | .basic c1 _ _ _ _ => (some (true,true,4),c1)
    | .reverse c1 _ _ _ => (some (true,false,4),c1)
  | 3 =>
    ((match o with
      | .basic _ d0 _ _ _ => d0
      | .reverse _ _ _ _ => some (true,true,2)),some (true,true,16))
  | 4 =>
    match o with
    | .basic _ _ e1 _ _ => (some (true,false,14),e1)
    | .reverse _ _ _ _ => (some (false,true,1),some (true,false,9))
  | 5 => (some (false,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,8),some (true,false,7))
  | 8 => (some (false,true,11),some (true,true,0))
  | 9 =>
    match o with
    | .basic _ _ _ j0 j1 => (j0,j1)
    | .reverse _ j1 _ _ => (some (false,false,14),j1)
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (true,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 =>
    match o with
    | .basic _ _ _ _ _ => (some (false,true,1),some (true,false,15))
    | .reverse _ _ _ _ => (some (false,false,2),some (false,false,14))
  | 15 =>
    match o with
    | .basic _ _ _ _ _ => (some (false,false,4),some (false,false,15))
    | .reverse _ _ p0 p1 => (p0,p1)
  | _ =>
    (some (false,true,11),match o with
      | .basic _ _ _ _ _ => some (true,true,2)
      | .reverse _ _ _ _ => some (false,true,3))

variable (o : Slots)

def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (e+1) (true::zero (t+1) (true::l))) (true::r)

def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 8 (zero t (true::l)) (one s (false::one b (false::zero a (true::r))))



theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go (table o) (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  let x := true::zero (t+1) (true::l)
  let y := false::true::r
  have start : Go (table o) 2 (trial e t l r) (L 6 (zero e x) y) := rfl
  have scan := Go.sweepL (show act (table o) 6 false=some (true,false,6) from rfl) e x y
  have last : Go (table o) 2 (L 6 x (one e y)) (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 6 (zero b (true::one s (zero (t+1) (true::l)))) (false::zero a (true::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go (table o) (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := false::zero a (true::r)
  have g := Go.sweepL (show act (table o) 6 false=some (true,false,6) from rfl)
    b (true::one s x) y
  have shift : Go (table o) 1 (L 6 (true::one s x) (one b y))
      (L 7 (one s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act (table o) 7 true=some (true,false,7) from rfl)
    s x (false::one b y)
  have finish : Go (table o) 1 (L 7 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := false::zero a (true::r)
  have first : Go (table o) 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act (table o) 11 true=some (true,true,11) from rfl)
    s x (false::one (b+1) y)
  have shift : Go (table o) 1 (R 11 (one s x) (false::one (b+1) y))
      (R 5 (true::one s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act (table o) 5 true=some (false,true,5) from rfl)
    (b+1) (true::one s x) y
  have bridge : Go (table o) 2 (R 5 (zero (b+1) (true::one s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go (table o) (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := zero (t+1) (true::l)
  let y := false::false::zero a (true::r)
  have first : Go (table o) 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 11 true=some (true,true,11) from rfl)
    s x y
  have shift : Go (table o) 4 (R 11 (one s x) y)
      (R 1 (false::true::one s x) (zero a (true::r))) := rfl
  have advance := Go.sweepR (show act (table o) 1 false=some (false,true,1) from rfl)
    a (false::true::one s x) (true::r)
  rw [rep_push] at advance
  have bridge : Go (table o) 2 (R 1 (zero (a+1) (true::one s x)) (true::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep o 0 a s t l r)).time (by omega)

theorem count (e i t : ℕ) (l r : Bits) :
    Go (table o) (sweepCost e i) (counter 0 e 1 (t+i) l r)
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
    Go (table o) (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count o e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial o e t l r).plus h

def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (zero (n-a+1) (true::l)) (zero a (true::r))

theorem found (a s : ℕ) (l r : Bits) :
    Go (table o) (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::false::zero a (true::r)
  have start : Go (table o) 1 (counter a 0 s 0 l r)
      (R 0 (true::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 0 true=some (false,true,0) from rfl)
    s (true::l) y
  have stop : Go (table o) 2 (R 0 (zero s (true::l)) y)
      (R 3 (zero (s+2) (true::l)) (zero a (true::r))) := rfl
  unfold gate
  rw [show a+s+1-a+1=s+2 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go (table o) (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := false::zero a (true::r)
  let y := false::one (b+1) tail
  have start : Go (table o) 1 (counter a (b+1) s 0 l r)
      (R 0 (true::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 0 true=some (false,true,0) from rfl)
    s (true::l) y
  let x := true::zero (s+1) (true::l)
  have bridge : Go (table o) 2 (R 0 (zero s (true::l)) y)
      (R 13 x (one b tail)) := rfl
  have first := Go.sweepR (show act (table o) 13 true=some (false,true,13) from rfl)
    b x tail
  have shift : Go (table o) 1 (R 13 (zero b x) tail)
      (R 1 (zero (b+1) x) (zero a (true::r))) := rfl
  have last := Go.sweepR (show act (table o) 1 false=some (false,true,1) from rfl)
    a (zero (b+1) x) (true::r)
  unfold zero at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

theorem trials (e t n : ℕ) (eq : e+t+2=n)
    (past : ∀ d, e+1<d → d<n → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n a ∧ Go (table o) (trialCost e t) (trial e t l r) (gate n a l r) := by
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

variable {n p q : ℕ}
theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go (table o) (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials o (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

def pair (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::false::true::l)) (true::zero (q+1) (true::true::r))

theorem left (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table o) (testTime p) (pair p q l r)
      (gate p (mark p) l (zero (q+1) (true::true::r))) := by
  have g := (test o hp l (zero (q+1) (true::true::r))).2
  unfold trial at g
  rw [show p-2+1=p-1 by omega] at g
  exact g

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table o) (q+4) (gate p 0 l (zero (q+1) (true::true::r)))
      (trial (q-2) 0 (zero (p+1) (true::l)) (true::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2,by omega⟩
  let x := true::false::true::zero (p+1) (true::l)
  have start : Go (table o) 6 (gate p 0 l (zero (e+2+1) (true::true::r)))
      (R 1 (false::x) (zero e (true::true::r))) := rfl
  have sweep := Go.sweepR (show act (table o) 1 false=some (false,true,1) from rfl)
    e (false::x) (true::true::r)
  rw [rep_push] at sweep
  exact (start.plus sweep).time (by omega)

theorem right (hp : p.Prime) (hq : 2≤q) (l r : Bits) :
    Go (table o) (testTime p+(q+4)+testTime q) (pair p q l r)
      (gate q (mark q) (zero (p+1) (true::l)) (true::r)) := by
  have g := left o hp.two_le q l r
  rw [(test o hp.two_le l r).1.zero.mpr hp] at g
  exact (g.plus (rightEntry o p hq l r)).plus (test o hq _ _).2

/-- Test just an initial interval of divisors. -/
theorem bounded (e t n : ℕ) (eq : e+t+2=n) (l r : Bits) :
    ∃ a, (a+1 ∣ n ∧ a≤e ∧ ∀ d, a+1<d → d≤e+1 → ¬d ∣ n) ∧
      Go (table o) (trialCost e t) (trial e t l r) (gate n a l r) := by
  induction e generalizing t with
  | zero =>
    have h := pass o 0 t l r
    rw [show t%(0+1)=0 by exact Nat.mod_one t] at h
    have out := found o 0 (t+1) l r
    rw [show 0+(t+1)+1=n by omega] at out
    exact ⟨0,⟨one_dvd n,by omega,by intros; omega⟩,h.plus out⟩
  | succ e ih =>
    have h := pass o (e+1) t l r
    rw [trialCost]
    by_cases edge : t%(e+2)=e+1
    · rw [ite_eq_left edge]
      rw [edge,Nat.sub_self] at h
      have out := found o (e+1) (t+1) l r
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
      have move := retry o (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,⟨mark.1,mark.2.1.trans (Nat.le_succ _),ext⟩,(h.plus (move.plus rest)).time (by omega)⟩

end TM17.Bridge
#print axioms TM17.Bridge.test
#print axioms TM17.Bridge.left
#print axioms TM17.Bridge.right


#print axioms TM17.Bridge.bounded
