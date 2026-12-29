import CapBase
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. Reworked for the split
unary divisor register and parametric 17-state controller at round 78.
-/
/-! This version counts every step, and identifies the final marker
as one less than the largest divisor permitted by the entry cap. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Cap
variable (o : Hole)

/-- Running cost of i residue updates at divisor e+1. -/
def sweepCost (e : ℕ) : ℕ → ℕ
  | 0 => 0
  | i+1 => sweepCost e i + if i%(e+1)=e then 2*(i+1+e)+9
      else 2*(i+1+(e-i%(e+1)-1))+7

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

def passCost (e t : ℕ) : ℕ := e+4+sweepCost e t

theorem pass (e t : ℕ) (l r : Bits) :
    Go (table o) (passCost e t) (trial e t l r)
      (counter (t%(e+1)) (e-t%(e+1)) (t+1) 0 l r) := by
  have h := count o e t 0 l r
  rw [Nat.zero_add] at h
  exact (beginTrial o e t l r).plus h

/-- I0 leaves a separator to the left of state D. -/
def gate (n a : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::one (n-a) (false::l)) (one a (false::r))

theorem found (a s : ℕ) (l r : Bits) :
    Go (table o) (s+3) (counter a 0 s 0 l r) (gate (a+s+1) a l r) := by
  let y := false::false::one a (false::r)
  have start : Go (table o) 1 (counter a 0 s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  have stop : Go (table o) 2 (R 0 (one s (false::l)) y)
      (R 3 (false::one (s+1) (false::l)) (one a (false::r))) := rfl
  unfold gate
  rw [show a+s+1-a=s+1 by omega]
  exact ((start.plus scan).plus stop).time (by omega)

theorem retry (a b s : ℕ) (l r : Bits) :
    Go (table o) (a+b+s+4) (counter a (b+1) s 0 l r) (trial (a+b) s l r) := by
  let tail := false::one a (false::r)
  let y := false::one (b+1) tail
  have start : Go (table o) 1 (counter a (b+1) s 0 l r)
      (R 0 (false::l) (one s y)) := rfl
  have scan := Go.sweepR (show act (table o) 0 true=some (true,true,0) from rfl)
    s (false::l) y
  let x := false::one (s+1) (false::l)
  have bridge : Go (table o) 2 (R 0 (one s (false::l)) y)
      (R 11 x (one b tail)) := rfl
  have first := Go.sweepR (show act (table o) 11 true=some (true,true,11) from rfl)
    b x tail
  have shift : Go (table o) 1 (R 11 (one b x) tail)
      (R 1 (one (b+1) x) (one a (false::r))) := rfl
  have last := Go.sweepR (show act (table o) 1 true=some (true,true,1) from rfl)
    a (one (b+1) x) (false::r)
  unfold one at last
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

/-- The true maximum in [1, cap], including a short cap left by a reset. -/
structure Marker (n cap a : ℕ) : Prop where
  divisor : a+1 ∣ n
  below : a+1 ≤ cap
  maximal : ∀ d, a+1 < d → d ≤ cap → ¬d ∣ n

def Adequate (n cap : ℕ) : Prop :=
  ¬ n.Prime → ∃ d, 2 ≤ d ∧ d ≤ cap ∧ d ∣ n

theorem Marker.zero {n cap a : ℕ} (h : Marker n cap a) (lt : cap < n)
    (enough : Adequate n cap) : a=0 ↔ n.Prime := by
  have := h.below
  constructor
  · intro eq
    by_contra np
    obtain ⟨d,ge,le,dvd⟩ := enough np
    exact h.maximal d (by omega) le dvd
  · intro hp
    by_contra ne
    exact (Nat.prime_def_lt'.mp hp).2 (a+1) (by omega) (by omega) h.divisor

theorem trials (e t n cap : ℕ) (eq : e+t+2=n) (hc : e+1 ≤ cap)
    (past : ∀ d, e+1<d → d≤cap → ¬d ∣ n) (l r : Bits) :
    ∃ a, Marker n cap a ∧ Go (table o) (trialCost e t) (trial e t l r) (gate n a l r) := by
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
      have past' : ∀ d, e+1<d → d≤cap → ¬d ∣ n := by
        intro d gt lt
        by_cases same : d=e+2
        · rw [same,←eq,hit]
          exact edge
        exact past d (by omega) lt
      obtain ⟨a,mark,rest⟩ := ih (t+1) (by omega) (by omega) past'
      have bound := Nat.mod_lt t (by omega : 0<e+2)
      have move := retry o (t%(e+2)) (e-t%(e+2)) (t+1) l r
      rw [show t%(e+2)+(e-t%(e+2))=e by omega] at move
      rw [show e+1-t%(e+2)=e-t%(e+2)+1 by omega] at h
      exact ⟨a,mark,(h.plus (move.plus rest)).time (by omega)⟩

end TM17.Cap
#print axioms TM17.Cap.count
#print axioms TM17.Cap.found
#print axioms TM17.Cap.retry
#print axioms TM17.Cap.Marker.zero
#print axioms TM17.Cap.trials
