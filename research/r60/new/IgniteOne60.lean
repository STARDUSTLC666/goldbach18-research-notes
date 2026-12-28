import IgniteFixed60
/-! Boot repair by changing just B0 and adding R. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 2500000
namespace Goldbach18.OneRepair60
abbrev Plug := ℕ → Row 18

def board (f : Plug) : Machine 18 := fun i =>
  match i.val with
  | 0 => (none,some (true,true,1))                   -- A
  | 1 => (some (false,true,17),some (true,true,6))   -- B
  | 2 => (some (false,false,15),some (true,false,2)) -- C
  | 3 => (some (false,false,5),some (false,true,16)) -- D
  | 4 => (some (false,true,14),some (false,false,9))  -- E
  | 5 => (some (true,false,16),some (false,false,3)) -- F
  | 9 => (some (true,false,15),some (true,false,9))  -- J
  | 14 => (some (false,true,3),some (true,true,0))  -- O
  | 15 => (some (false,true,14),some (true,false,2)) -- P
  | 16 => (some (true,false,4),some (true,true,16))  -- Q
  | 17 => (some (true,true,10),some (true,false,3)) -- R
  | j => f j

variable (f : Plug)
def left (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 18) (false::l) (false::one (p+1) (false::one (q+1) (false::r)))
def right (p q : ℕ) (l r : Bits) :=
  R (14 : Fin 18) (false::one (q+1) (false::one (p+1) (false::false::l))) r

theorem unit (q : ℕ) :
    run (board f) (pair 14 1 q) 10 = some (output 0 (q+1)) := by
  have h : Go (board f) 10 (pairTape 14 1 q [] [])
      (R 0 [true,false,false] (false::one (q+1) [false])) := rfl
  have g := iterate_sound h
  rwa [view_pairTape allZero_nil allZero_nil,Gate45.output_view] at g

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
  R (14 : Fin 18) (false::l) (one (a+3) (false::r))
def start (a : ℕ) (l r : Bits) :=
  R (6 : Fin 18) (true::true::true::false::l) (one a (false::r))
def good (a : ℕ) (l r : Bits) :=
  R (14 : Fin 18) (false::one (a+3) (false::l)) r
def bad (a : ℕ) (l r : Bits) :=
  L (15 : Fin 18) l (false::one (a+3) (false::r))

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
def wheel : ℕ → Row 18
  | 6 => (some (false,true,14),some (false,true,7))    -- G
  | 7 => (some (false,false,10),some (true,true,8))   -- H
  | 8 => (some (false,false,9),some (true,true,7))    -- I
  | 10 => (some (true,true,15),some (true,false,11))  -- K
  | 11 => (some (true,true,13),some (true,false,12))  -- L
  | 12 => (some (true,true,13),some (true,false,10))  -- M
  | 13 => (some (false,true,14),some (true,true,13))  -- N
  | _ => (none,none)
abbrev rows := wheel
abbrev tm := board rows
abbrev sieve := Port56.Wheel57.sieve


def evenSlot (j : ℕ) : Fin 18 := if j%2=0 then 7 else 8
def thirdSlot (j : ℕ) : Fin 18 := if j%3=0 then 10 else if j%3=1 then 11 else 12

theorem zig (n i : ℕ) (l r : Bits) :
    Go tm n (R (evenSlot i) l (one n r))
      (R (evenSlot (i+n)) (one n l) r) := by
  induction n generalizing i l with
  | zero => rfl
  | succ n ih =>
    have h : act tm (evenSlot i) true=some (true,true,evenSlot (i+1)) := by
      unfold evenSlot
      split_ifs <;> first | rfl | omega
    have v := (Go.stepR h l (one n r)).plus (ih (i+1) (true::l))
    unfold one at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

theorem zag (n i : ℕ) (l r : Bits) :
    Go tm n (L (thirdSlot i) (one n l) r)
      (L (thirdSlot (i+n)) l (one n r)) := by
  induction n generalizing i r with
  | zero => rfl
  | succ n ih =>
    have h : act tm (thirdSlot i) true=some (true,false,thirdSlot (i+1)) := by
      unfold thirdSlot
      split_ifs <;> first | rfl | omega
    have v := (Go.stepL h (one n l) r).plus (ih (i+1) (true::r))
    unfold one at v
    rw [rep_push,show i+1+n=i+(n+1) by omega] at v
    exact v.time (by omega)

def wing (l : Bits) := false::one 3 (false::l)
theorem forwardMark (n : ℕ) (l r : Bits) :
    Go tm (1+n) (start (n+1) l r)
      (R (evenSlot n) (one n (wing l)) (false::r)) := by
  have x : Go tm 1 (start (n+1) l r) (R (evenSlot 0) (wing l) (one n (false::r))) := rfl
  have y := zig n 0 (wing l) (false::r)
  rw [Nat.zero_add] at y
  exact x.plus y

theorem rightEven (n : ℕ) (l r : Bits) (h : n%2 ≠ 0) :
    Go tm (2*n+7) (start (n+1) l r) (bad (n+1) l r) := by
  have v := forwardMark n l r
  rw [evenSlot,ite_eq_right h] at v
  have b := Go.stepL (show act tm 8 false=some (false,false,9) from rfl)
    (one n (wing l)) r
  have c := Go.sweepL (show act tm 9 true=some (true,false,9) from rfl)
    n (wing l) (false::r)
  have e : Go tm 5 (L 9 (wing l) (one n (false::r))) (bad (n+1) l r) := rfl
  exact (((v.plus b).plus c).plus e).time (by omega)

theorem backwardMark (n : ℕ) (l r : Bits) (h : n%2 = 0) :
    Go tm (1+n+1+n) (start (n+1) l r)
      (L (thirdSlot n) (wing l) (one n (false::r))) := by
  have v := forwardMark n l r
  rw [evenSlot,ite_eq_left h] at v
  have b := Go.stepL (show act tm 7 false=some (false,false,10) from rfl)
    (one n (wing l)) r
  have c := zag n 0 (wing l) (false::r)
  rw [Nat.zero_add] at c
  exact (v.plus b).plus c

theorem rightThird (n : ℕ) (l r : Bits)
    (h : (n+1)%2=0) (g : (n+1)%3=0) :
    Go tm (2*(n+1)+9) (start (n+1+1) l r) (bad (n+1+1) l r) := by
  have v := backwardMark (n+1) l r h
  rw [thirdSlot,ite_eq_left g] at v
  have b : Go tm 7 (L 10 (wing l) (one (n+1) (false::r))) (bad (n+1+1) l r) := rfl
  exact (v.plus b).time (by omega)

theorem clear (n : ℕ) (l r : Bits) (h : n%2=0) (g : n%3≠0) :
    Go tm (3*n+4) (start (n+1) l r) (good (n+1) l r) := by
  have v := backwardMark n l r h
  have e : act tm (thirdSlot n) false=some (true,true,13) := by
    unfold thirdSlot
    rw [ite_eq_right g]; split_ifs <;> rfl
  have b := Go.stepR e (one 3 (false::l)) (one n (false::r))
  have c := Go.sweepR (show act tm 13 true=some (true,true,13) from rfl)
    n (one 4 (false::l)) (false::r)
  have d := Go.stepR (show act tm 13 false=some (false,true,14) from rfl)
    (one n (one 4 (false::l))) r
  have t := (((v.plus b).plus c).plus d)
  unfold one at t
  rw [rep_add] at t
  exact t.time (by omega)

theorem works : Test rows sieve where
  yes a l r h := by
    cases a with
    | zero => exact ⟨1,rfl⟩
    | succ n =>
      by_cases e : n=0
      · subst n; exact ⟨4,rfl⟩
      unfold sieve Port56.Wheel57.sieve at h
      exact Run.ofGo (clear n l r (by omega) (by omega))
  no a l r h := by
    unfold sieve Port56.Wheel57.sieve at h
    cases a with
    | zero => omega
    | succ n =>
      by_cases e : n%2=0
      · cases n with
        | zero => omega
        | succ n => exact Run.ofGo (rightThird n l r e (by omega))
      exact Run.ofGo (rightEven n l r e)


theorem allPrimes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches tm (pair 14 p q) (pair 14 (p+q) 2) :=
  (works.updates p q hp.two_le hq.two_le).1
    ⟨Port56.Wheel57.faithful hp,Port56.Wheel57.faithful hq⟩

theorem through24 {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (lp : p≤24) (lq : q≤24) :
    (p.Prime ∧ q.Prime → reaches tm (pair 14 p q) (pair 14 (p+q) 2)) ∧
    (¬(p.Prime ∧ q.Prime) → reaches tm (pair 14 p q) (pair 14 (p-1) (q+1))) := by
  have t := works.updates p q hp hq
  unfold sieve at t
  rwa [Port56.Wheel57.correct hp (by omega),Port56.Wheel57.correct hq (by omega)] at t


theorem boot : run tm (blank 5) 31=some (pair 14 2 2) := by
  have h : Go tm 31 (R 5 (zero 3 []) (zero 7 []))
      (pairTape 14 2 2 [false] []) := rfl
  have a : view (R (5 : Fin 18) (zero 3 []) (zero 7 []))=blank 5 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 3 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 6 allZero_nil j
  have t := iterate_sound h
  rwa [a,view_pairTape (allZero_cons allZero_nil) allZero_nil] at t

theorem boundary (q : ℕ) : run tm (pair 14 1 q) 10=some (output 0 (q+1)) :=
  unit rows q

theorem terminal (n : ℕ) : step tm (output 0 n)=none := halt rows n

open Cross49
variable {f : Plug} {p q n : ℕ} {P : ℕ → Prop}

abbrev grows (f : Plug) (p q : ℕ) :=
  reaches (board f) (pair 14 p q) (pair 14 (p+q) 2)
abbrev drops (f : Plug) (p q : ℕ) :=
  reaches (board f) (pair 14 p q) (pair 14 (p-1) (q+1))
def Progress (f : Plug) : Prop :=
  ∀ p q : ℕ, 2 ≤ p → 2 ≤ q → grows f p q ∨ drops f p q

lemma Test.progress (h : Test f P) : Progress f := by
  intro p q hp hq
  have t := h.updates p q hp hq
  by_cases a : P p ∧ P q
  · exact Or.inl (t.1 a)
  exact Or.inr (t.2 a)

theorem Progress.finish (u : Progress f) (hp : 1 ≤ p) (hq : 2 ≤ q) {z : Config 18}
    (r : run (board f) (pair 14 p q) n=some z) (stop : step (board f) z=none) :
    ∃ w : ℕ, z=output 0 (p+q+2*w) := by
  induction n using Nat.strong_induction_on generalizing p q with
  | ind n ih =>
    rcases eq_or_lt_of_le hp with i|i
    · subst p
      have d := unit f q
      obtain ⟨j,_,g⟩ := after stop r d
      obtain ⟨l,e,_⟩ := after (halt f _) d r
      have : j=0 := by omega
      subst j
      exact ⟨0,by rw [show 1+q+2*0=q+1 by omega];exact (Option.some.inj g).symm⟩
    rcases u p q i hq with ⟨a,t,s⟩|⟨a,t,s⟩
    · obtain ⟨j,e,g⟩ := after stop r s
      obtain ⟨w,d⟩ := ih j (by omega) (by omega) le_rfl g
      exact ⟨w+1,by rw [show p+q+2*(w+1)=p+q+2+2*w by omega];exact d⟩
    obtain ⟨j,e,g⟩ := after stop r s
    obtain ⟨w,d⟩ := ih j (by omega) (by omega) (by omega) g
    rw [show p-1+(q+1)=p+q by omega] at d
    exact ⟨w,d⟩

theorem Progress.exclusive (u : Progress f) (hq : 2≤q) :
    ¬(grows f 2 q ∧ drops f 2 q) := by
  rintro ⟨⟨t,_,g⟩,d⟩
  have h : reaches (board f) (pair 14 2 q) (output 0 (q+1+1)) :=
    reaches.trans d ⟨10,by decide,unit f (q+1)⟩
  obtain ⟨i,_,x⟩ := h
  obtain ⟨j,_,y⟩ := after (halt f _) x g
  obtain ⟨w,k⟩ := u.finish (p:=2+q) (q:=2) (by omega) le_rfl y (halt f _)
  have := Unit51.length_eq k
  omega


theorem firstMiss : ¬drops rows 2 25 := by
  intro d
  exact works.progress.exclusive (q:=25) (by decide)
    ⟨(works.updates 2 25 le_rfl (by decide)).1 (by decide +kernel),d⟩

def window (n : ℕ) : Prop :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n →
    (p.Prime ∧ q.Prime → grows rows p q) ∧
    (¬(p.Prime ∧ q.Prime) → drops rows p q)

theorem maxWindow : IsGreatest {n | window n} 24 := by
  refine ⟨fun _ _ h k i j => through24 h k i j,?_⟩
  intro n good
  by_contra! h
  exact firstMiss ((good 2 25 le_rfl (by decide) (by omega) (by omega)).2 (by decide +kernel))

end Goldbach18.OneRepair60
#print axioms Goldbach18.OneRepair60.firstMiss
#print axioms Goldbach18.OneRepair60.maxWindow

#print axioms Goldbach18.OneRepair60.boot
#print axioms Goldbach18.OneRepair60.boundary
#print axioms Goldbach18.OneRepair60.terminal
#print axioms Goldbach18.OneRepair60.allPrimes
#print axioms Goldbach18.OneRepair60.through24
