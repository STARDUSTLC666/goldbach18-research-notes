import BootResults57
/-! A 17-state construction for the two-block rules with a short seed.
No all-zero boot is assumed here. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
namespace Goldbach18.Compact60
theorem output_view (z : Fin 17) (n : ℕ) :
    view (R z [true,false,false] (false::one n [false])) = output z n := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc i =>
    cases i with
    | zero =>
      change true = (output z n).2 (-1)
      simp [output]
    | succ i =>
      change ([false,false] : Bits)[i]?.getD false = decide (Int.negSucc (i+1) = -1 ∨
        (1 ≤ Int.negSucc (i+1) ∧ Int.negSucc (i+1) ≤ n))
      rw [allZero_cons (allZero_cons allZero_nil) i]
      symm
      apply decide_eq_false
      omega
  | ofNat j =>
    cases j with
    | zero =>
      change false = (output z n).2 0
      simp [output]
    | succ j =>
      change (one n [false])[j]?.getD false = decide
        (((j+1 : ℕ) : ℤ) = -1 ∨ (1 ≤ ((j+1 : ℕ) : ℤ) ∧ ((j+1 : ℕ) : ℤ) ≤ n))
      have a := allZero_cons allZero_nil (j-n)
      apply Bool.eq_iff_iff.mpr
      rw [read_rep,decide_eq_true_eq,a]
      simp
      omega


abbrev Plug := ℕ → Row 17

def board (f : Plug) : Machine 17 := fun i =>
  match i.val with
  | 0 => (none,some (true,true,1))                   -- A
  | 1 => (some (false,false,5),some (true,true,6))   -- B
  | 2 => (some (false,false,15),some (true,false,2)) -- C
  | 3 => (some (false,false,5),some (false,true,16)) -- D
  | 4 => (some (false,true,14),some (false,false,9))  -- E
  | 5 => (some (true,false,16),some (false,false,3)) -- F
  | 9 => (some (true,false,15),some (true,false,9))  -- J
  | 14 => (some (false,true,3),some (true,true,0))  -- O
  | 15 => (some (false,true,14),some (true,false,2)) -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  | j => f j

variable (f : Plug)
def left (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 17) (false::l) (false::one (p+1) (false::one (q+1) (false::r)))
def right (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 17) (false::one (q+1) (false::one (p+1) (false::false::l))) r

theorem unit (q : ℕ) :
    run (board f) (pair 14 1 q) 8 = some (output 0 (q+1)) := by
  have h : Go (board f) 8 (pairTape 14 1 q [] [])
      (R 0 [true,false,false] (false::one (q+1) [false])) := rfl
  have g := iterate_sound h
  rwa [view_pairTape allZero_nil allZero_nil,output_view] at g

theorem halt (n : ℕ) : step (board f) (output 0 n)=none := output_halt rfl _

theorem across (n : ℕ) (l r : Bits) :
    Go (board f) (n+2) (L 15 (one (n+1) (false::l)) r)
      (L 15 l (false::one (n+1) r)) := by
  have a := Go.stepL (show act (board f) 15 true=some (true,false,2) from rfl)
    (one n (false::l)) r
  have b := Go.sweepL (show act (board f) 2 true=some (true,false,2) from rfl)
    n (false::l) (true::r)
  have c := Go.stepL (show act (board f) 2 false=some (false,false,15) from rfl)
    l (one (n+1) r)
  rw [rep_push] at b
  exact ((a.plus b).plus c).time (by omega)

lemma turn (l r : Bits) : Go (board f) 4
    (R 14 (false::true::l) (false::false::r))
    (L 4 (true::l) (true::true::false::r)) := rfl
theorem ordinary (a q : ℕ) (l r : Bits) :
    Go (board f) (2*(a+1)+5) (left (a+1) q l r)
      (pairTape 14 a (q+1) (false::l) r) := by
  let T := one (q+1) (false::r)
  have first :=  Go.stepR (show act (board f) 14 false=some (false,true,3) from rfl) (false::l) (one (a+1+1) (false::T))
  have g := Go.stepR (show act (board f) 3 true=some (false,true,16) from rfl) (false::false::l) (one (a+1) (false::T))
  have h := Go.sweepR (show act (board f) 16 true=some (true,true,16) from rfl) (a+1) (false::false::false::l) (false::T)
  have x := Go.stepL (show act (board f) 16 false=some (true,false,4) from rfl) (one (a+1) (false::false::false::l)) T
  have d := Go.stepL (show act (board f) 4 true=some (false,false,9) from rfl) (one a (false::false::false::l)) (true::T)
  have e := Go.sweepL (show act (board f) 9 true=some (true,false,9) from rfl) a (false::false::false::l) (false::true::T)
  have j := Go.stepL (show act (board f) 9 false=some (true,false,15) from rfl) (false::false::l) (one a (false::true::T))
  have m := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl) (false::l) (true::one a (false::true::T))
  exact (((((((first.plus g).plus h).plus x).plus d).plus e).plus j).plus m).time (by omega)

theorem temporary (p q : ℕ) (l r : Bits) :
    Go (board f) (4+p+q+5) (right p q l (false::false::r))
      (left (p+q+1) 1 l r) := by
  let T := one (p+1) (false::false::l)
  let V := true::true::false::r
  have first :=  turn f (one q (false::T)) r
  have g := Go.stepL (show act (board f) 4 true=some (false,false,9) from rfl) (one q (false::T)) V
  have h := Go.sweepL (show act (board f) 9 true=some (true,false,9) from rfl) q (false::T) (false::V)
  have j := Go.stepL (show act (board f) 9 false=some (true,false,15) from rfl) T (one q (false::V))
  have z := across f p (false::l) (true::one q (false::V))
  have m := Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl) l (false::one (p+q+2) (false::V))
  have w := (((first.plus g).plus h).plus j).plus z
  have sum : one (p+1) (true::one q (false::V)) = one (p+q+2) (false::V) := by
    change one (p+1) (one (q+1) (false::V)) = _
    unfold one; rw [rep_add,show p+1+(q+1)=p+q+2 by omega]
  rw [sum] at w
  exact (w.plus m).time (by omega)

theorem combined (p q : ℕ) (l r : Bits) :
    Go (board f) (4+3*p+3*q+12) (right p q l (false::false::r))
      (pairTape 14 (p+q) 2 (false::l) r) := by
  exact ((temporary f p q l r).plus (ordinary f (p+q) 1 l r)).time (by omega)

variable {f : Plug} {P : ℕ → Prop}

def input (a : ℕ) (l r : Bits) :=
  R (14 : Fin 17) (false::l) (one (a+3) (false::r))
def start (a : ℕ) (l r : Bits) :=
  R (6 : Fin 17) (true::true::true::false::l) (one a (false::r))
def good (a : ℕ) (l r : Bits) :=
  R (14 : Fin 17) (false::one (a+3) (false::l)) r
def bad (a : ℕ) (l r : Bits) :=
  L (15 : Fin 17) l (false::one (a+3) (false::r))

structure Test (f : Plug) (P : ℕ → Prop) : Prop where
  yes : ∀ a l r, P (a+2) → Run (board f) (start a l r) (good a l r)
  no : ∀ a l r, ¬P (a+2) → Run (board f) (start a l r) (bad a l r)

lemma beginTest (f : Plug) (a : ℕ) (l r : Bits) :
    Go (board f) 3 (input a l r) (start a l r) := rfl

namespace Test
variable (w : Test f P)
include w

theorem hit (a b : ℕ) (l r : Bits) (h : P (a+2) ∧ P (b+2)) :
    Run1 (board f) (pairTape 14 (a+2) (b+2) (false::l) r)
      (right (a+2) (b+2) l r) := by
  have p := (Run1.ofGo (by decide)
    (beginTest f a (false::l) (one (b+3) (false::r)))).trans_run (w.yes a _ _ h.1)
  have q := (Run.ofGo (beginTest f b (one (a+3) (false::false::l)) r)).trans
    (w.yes b _ _ h.2)
  exact p.trans_run q

theorem miss (a b : ℕ) (l r : Bits) (h : ¬(P (a+2) ∧ P (b+2))) :
    Run1 (board f) (pairTape 14 (a+2) (b+2) (false::l) r)
      (left (a+2) (b+2) l r) := by
  have x := Run1.ofGo (by decide) (beginTest f a (false::l) (one (b+3) (false::r)))
  have z := Run.ofGo (Go.stepR (show act (board f) 15 false=some (false,true,14) from rfl)
    l (false::one (a+3) (false::one (b+3) (false::r))))
  by_cases u : P (a+2)
  · have p := x.trans_run (w.yes a _ _ u)
    have q := (Run.ofGo (beginTest f b (one (a+3) (false::false::l)) r)).trans
      (w.no b _ _ (fun v => h ⟨u,v⟩))
    have s := Run.ofGo (across f (a+2) (false::l) (false::one (b+3) (false::r)))
    exact (((p.trans_run q).trans_run s).trans_run z)
  exact (x.trans_run (w.no a _ _ u)).trans_run z

theorem updates (p q : ℕ) (hp : 2≤p) (hq : 2≤q) :
    (P p ∧ P q → reaches (board f) (pair 14 p q) (pair 14 (p+q) 2)) ∧
    (¬(P p ∧ P q) → reaches (board f) (pair 14 p q) (pair 14 (p-1) (q+1))) := by
  obtain ⟨a,rfl⟩ : ∃ a,p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,q=b+2 := ⟨q-2,by omega⟩
  constructor
  · intro h
    have g := ((w.hit a b [] [false,false] h).trans_run
      (Run.ofGo (combined f (a+2) (b+2) [] []))).reaches
    rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
      view_pairTape (allZero_cons allZero_nil) allZero_nil] at g
  intro h
  have g := ((w.miss a b [] [] h).trans_run (Run.ofGo (ordinary f (a+1) (b+2) [] []))).reaches
  rwa [view_pairTape (allZero_cons allZero_nil) allZero_nil,
    view_pairTape (allZero_cons allZero_nil) allZero_nil] at g

end Test
end Goldbach18.Compact60
#print axioms Goldbach18.Compact60.unit
#print axioms Goldbach18.Compact60.Test.updates
