import Tape68
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the Lift17
controller with K0 = 0RD and the TM17 tape semantics.
-/
set_option autoImplicit false
set_option maxHeartbeats 1600000
namespace TM17.Lift

def board : Machine 17
  | 0 => (some (true,true,10),some (true,true,0))
  | 1 => (some (false,false,4),some (false,true,1))
  | 2 => (some (false,true,2),some (true,true,16))
  | 3 => (some (true,false,14),some (true,true,3))
  | 4 => (some (false,false,6),none)
  | 5 => (some (true,false,12),some (false,true,5))
  | 6 => (some (true,false,6),some (false,false,7))
  | 7 => (some (true,false,7),some (true,false,8))
  | 8 => (some (false,true,0),some (true,true,11))
  | 9 => (some (false,false,14),some (true,false,3))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (true,true,5),some (false,true,11))
  | 12 => (some (false,false,6),some (true,true,1))
  | 13 => (some (false,true,1),some (false,true,13))
  | 14 => (some (false,true,2),some (false,false,15))
  | 15 => (some (false,false,9),some (true,false,15))
  | _ => (some (false,false,9),some (true,true,13))

/-- Test divisor e+1 of n=e+t+2. -/
def trial (e t : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (e+1) (one (t+2) (false::l))) (false::r)

/-- The current residue is a, and the trial divisor is a+b+1. -/
def counter (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 8 (one t (false::l)) (one s (false::one b (false::one a (false::r))))



theorem beginTrial (e t : ℕ) (l r : Bits) :
    Go board (e+4) (trial e t l r) (counter 0 e 1 t l r) := by
  have start : Go board 2 (trial e t l r)
      (L 6 (zero e (one (t+2) (false::l))) (false::false::r)) := rfl
  have scan := Go.sweepL (show act board 6 false=some (true,false,6) from rfl)
    e (one (t+2) (false::l)) (false::false::r)
  have last : Go board 2 (L 6 (one (t+2) (false::l)) (one e (false::false::r)))
      (counter 0 e 1 t l r) := rfl
  exact ((start.plus scan).plus last).time (by omega)

/-- E0 and M0 have the same action. Start the common return at G. -/
def back (a b s t : ℕ) (l r : Bits) : Tape 17 :=
  L 6 (zero b (true::zero s (one (t+1) (false::l)))) (false::one a (false::r))

theorem returnSweep (a b s t : ℕ) (l r : Bits) :
    Go board (b+s+2) (back a b s t l r) (counter a b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have g := Go.sweepL (show act board 6 false=some (true,false,6) from rfl)
    b (true::zero s x) y
  have shift : Go board 1 (L 6 (true::zero s x) (one b y))
      (L 7 (zero s x) (false::one b y)) := rfl
  have h := Go.sweepL (show act board 7 false=some (true,false,7) from rfl)
    s x (false::one b y)
  have finish : Go board 1 (L 7 x (one s (false::one b y)))
      (counter a b (s+1) t l r) := rfl
  exact (((g.plus shift).plus h).plus finish).time (by omega)

theorem increment (a b s t : ℕ) (l r : Bits) :
    Go board (2*(s+b)+7)
      (counter a (b+1) s (t+1) l r) (counter (a+1) b (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::one a (false::r)
  have first : Go board 1 (counter a (b+1) s (t+1) l r)
      (R 11 x (one s (false::one (b+1) y))) := rfl
  have scan := Go.sweepR (show act board 11 true=some (false,true,11) from rfl)
    s x (false::one (b+1) y)
  have shift : Go board 1 (R 11 (zero s x) (false::one (b+1) y))
      (R 5 (true::zero s x) (one (b+1) y)) := rfl
  have advance := Go.sweepR (show act board 5 true=some (false,true,5) from rfl)
    (b+1) (true::zero s x) y
  have bridge : Go board 2 (R 5 (zero (b+1) (true::zero s x)) y)
      (back (a+1) b s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep (a+1) b s t l r)).time (by omega)

theorem wrap (a s t : ℕ) (l r : Bits) :
    Go board (2*(s+a)+9)
      (counter a 0 s (t+1) l r) (counter 0 a (s+1) t l r) := by
  let x := one (t+1) (false::l)
  let y := false::false::one a (false::r)
  have first : Go board 1 (counter a 0 s (t+1) l r)
      (R 11 x (one s y)) := rfl
  have scan := Go.sweepR (show act board 11 true=some (false,true,11) from rfl)
    s x y
  have shift : Go board 4 (R 11 (zero s x) y)
      (R 1 (false::true::zero s x) (one a (false::r))) := rfl
  have advance := Go.sweepR (show act board 1 true=some (false,true,1) from rfl)
    a (false::true::zero s x) (false::r)
  rw [rep_push] at advance
  have bridge : Go board 2 (R 1 (zero (a+1) (true::zero s x)) (false::r))
      (back 0 a s t l r) := rfl
  have path := (((first.plus scan).plus shift).plus advance).plus bridge
  exact (path.plus (returnSweep 0 a s t l r)).time (by omega)

/-- Running cost of i residue updates at divisor e+1. -/
def sweepCost (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sweepCost e i + if i%(e+1)=e then 2*(i+1+e)+9
      else 2*(i+1+(e-i%(e+1)-1))+7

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
      exact h.plus (wrap e (i+1) t l r)
    · rw [ite_eq_right edge,Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.plus (increment _ _ _ _ l r)

def passCost (e t : ℕ) : ℕ := e+4+sweepCost e t

theorem pass (e t : ℕ) (l r : Bits) :
    Go board (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial e t l r).plus h

/-- K0 leaves a separator between the two runs. -/
def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::one (n-a) (false::l)) (one a (false::r))

theorem found (a s : ℕ) (l r : Bits) :
    Go board (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::false::one a (false::r)
  have start : Go board 1 (counter a 0 s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act board 0 true=some (true,true,0) from rfl)
    s (false::l) y
  have stop : Go board 2 (R 0 (one s (false::l)) y)
      (R 3 (false::one (s+1) (false::l)) (one a (false::r))) := rfl
  unfold gate
  rw [show a+s+1-a=s+1 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go board (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := false::one a (false::r)
  let y := false::one (b+1) tail
  have start : Go board 1 (counter a (b+1) s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act board 0 true=some (true,true,0) from rfl)
    s (false::l) y
  let x := one (s+2) (false::l)
  have bridge : Go board 2 (R 0 (one s (false::l)) y)
      (R 13 x (one b tail)) := rfl
  have first := Go.sweepR (show act board 13 true=some (false,true,13) from rfl)
    b x tail
  have shift : Go board 1 (R 13 (zero b x) tail)
      (R 1 (zero (b+1) x) (one a (false::r))) := rfl
  have last := Go.sweepR (show act board 1 true=some (false,true,1) from rfl)
    a (zero (b+1) x) (false::r)
  unfold zero at last
  rw [rep_add] at last
  have path := (((start.plus scan).plus bridge).plus first).plus shift
  exact (path.plus last).time (by omega)

lemma hit (e t : ℕ) : e+1 ∣ e+t+2 ↔ t%(e+1)=e := by
  rw [Nat.dvd_iff_mod_eq_zero,show e+t+2=e+1+(t+1) by omega,
    Nat.add_mod_left,←Nat.mod_add_mod t (e+1) 1]
  have h := Nat.mod_lt t (by omega : 0<e+1)
  by_cases eq : t%(e+1)=e
  · rw [eq,Nat.mod_self]
    exact iff_of_true rfl rfl
  · rw [Nat.mod_eq_of_lt (by omega : t%(e+1)+1<e+1)]
    omega

def trialCost : ℕ → ℕ → ℕ
  | 0,t => passCost 0 t+(t+4)
  | e+1,t => passCost (e+1) t + if t%(e+2)=e+1 then t+4
      else (e+t+5)+trialCost e (t+1)

/-- A terminal marker a represents the largest divisor strictly below n. -/
structure Marker (n a : ℕ) : Prop where
  divisor : a+1 ∣ n
  proper : a+1 < n
  maximal : ∀ d, a+1 < d → d < n → ¬d ∣ n

theorem Marker.zero {n a : ℕ} (h : Marker n a) : a=0 ↔ n.Prime := by
  have := h.proper
  constructor
  · intro eq
    exact Nat.prime_def_lt'.mpr ⟨by omega,fun d ge lt => h.maximal d (by omega) lt⟩
  · intro hp
    by_contra ne
    exact (Nat.prime_def_lt'.mp hp).2 (a+1) (by omega) h.proper h.divisor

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

variable {n a p q : ℕ}

theorem Marker.size (h : Marker n a) : a+1=n/n.minFac := by
  have small := h.proper
  have positive : 0<n := by omega
  have ge := (Nat.minFac_prime (by omega : n≠1)).two_le
  apply le_antisymm
  · obtain ⟨z,hz⟩ := h.divisor
    have big : 2≤z := by
      rcases z with _|_|z
      · rw [Nat.mul_zero] at hz;omega
      · rw [Nat.mul_one] at hz;omega
      · omega
    have minle := Nat.minFac_le_of_dvd (n:=n) big ⟨a+1,by rw [Nat.mul_comm];exact hz⟩
    apply (Nat.le_div_iff_mul_le (Nat.minFac_pos n)).mpr
    exact (Nat.mul_le_mul_left (a+1) minle).trans hz.ge
  · by_contra! larger
    exact h.maximal _ larger (Nat.div_lt_self positive ge)
      ⟨n.minFac,(Nat.div_mul_cancel (Nat.minFac_dvd n)).symm⟩

def mark (n : ℕ) : ℕ := n/n.minFac-1
def testTime (n : ℕ) : ℕ := trialCost (n-2) 0


theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧
    Go board (testTime n) (trial (n-2) 0 l r) (gate n (mark n) l r) := by
  obtain ⟨a,h,g⟩ := trials (n-2) 0 n (by omega) (by intros;omega) l r
  have eq : mark n=a := by unfold mark;rw [←h.size];rfl
  rw [eq]
  exact ⟨h,g⟩

end TM17.Lift
#print axioms TM17.Lift.Marker.zero
#print axioms TM17.Lift.test
