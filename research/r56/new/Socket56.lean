import Port56
/-! Only the one-block test is needed to implement the entire specification
in this layout. No assumption on the test time or its work tape. -/
set_option autoImplicit false
set_option maxRecDepth 8000
set_option maxHeartbeats 600000
namespace Goldbach18.Port56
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

lemma empty : view (R (5 : Fin 18) (zero 6 []) (zero 4 []))=blank 5 := by
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => exact allZero_zero 6 allZero_nil j
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j => exact allZero_zero 3 allZero_nil j

lemma bootFirst (f : Plug) :
    Go (board f) 9 (R 5 (zero 6 []) (zero 4 [])) (start 0 [true,false,false] [false,false]) := rfl

lemma bootLast (f : Plug) :
    Go (board f) 22 (good 0 [true,false,false] [false,false]) (pairTape 14 2 2 [false] []) :=
  combined f 0 2 [] []

theorem boot32 (f : Plug) (h : act (board f) 6 false=some (false,true,14)) :
    run (board f) (blank 5) 32=some (pair 14 2 2) := by
  have x := Go.stepR h [true,true,true,false,true,false,false] [false,false]
  have g := iterate_sound (((bootFirst f).plus x).plus (bootLast f))
  rwa [empty,view_pairTape (allZero_cons allZero_nil) allZero_nil] at g

namespace Test
variable (w : Test f P)
include w

theorem boot (p : P 2) : reaches (board f) (blank 5) (pair 14 2 2) := by
  have g := (((Run1.ofGo (by decide) (bootFirst f)).trans_run
    (w.yes 0 _ _ p)).trans_run (Run.ofGo (bootLast f))).reaches
  rwa [empty,view_pairTape (allZero_cons allZero_nil) allZero_nil] at g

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
theorem complete (h : Test f Nat.Prime) : Spec (board f) 5 14 17 where
  sep := by decide
  boot := h.boot Nat.prime_two
  rules := h.updates
  boundary := fun q _ => ⟨6,by decide,unit f q⟩
  halt := halt f

end Goldbach18.Port56
#print axioms Goldbach18.Port56.boot32
#print axioms Goldbach18.Port56.Test.boot
#print axioms Goldbach18.Port56.Test.updates
#print axioms Goldbach18.Port56.complete
