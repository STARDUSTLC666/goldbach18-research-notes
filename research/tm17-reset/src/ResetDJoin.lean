import ResetDBase
/-!
A modification of skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for third-party
attribution. This 17-state reset has a different controller, B entry,
D blank start and three freely assignable instruction slots.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.ResetD
open Split (trial)
variable (o : Slots) {p q : ℕ}

/-- Two marked cells at -p-1 and -p, plus the positive interval [1,q]. -/
def pair (p q : ℕ) : Config 17 :=
  (1,fun i : ℤ => decide (i= -(p:ℤ) ∨ i= -(p:ℤ)-1 ∨ (1≤i ∧ i≤(q:ℤ))))

def pairZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::false::l)) (false::one q (false::false::r))

theorem viewPair (hp : 1≤p) (hq : 1≤q) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (pairZ p q l r)=pair p q := by
  obtain ⟨j,rfl⟩ : ∃ j,q=j+1 := ⟨q-1,by omega⟩
  have eq := Split.viewPair p j hp hl hr
  have same : Split.pair' p j=pair p (j+1) := by
    refine Prod.ext rfl ?_
    funext i
    simp [pair, Split.pair']
  exact eq.trans same

theorem bootZ : Go (table o) 87 (R 3 (zero 3 []) (zero 10 [])) (pairZ 4 2 [] []) := by
  rfl

lemma blankView (i j : ℕ) : view (R (3 : Fin 17) (zero i []) (zero (j+1) []))=blank 3 := by
  refine Prod.ext rfl ?_
  funext k
  cases k with
  | negSucc n => exact allZero_zero i allZero_nil n
  | ofNat n =>
    cases n with
    | zero => rfl
    | succ n => exact allZero_zero j allZero_nil n

theorem boot : run (table o) (blank 3) 87=some (pair 4 2) := by
  have h := iterate_sound (bootZ o)
  rwa [blankView,viewPair (by decide : 1≤4) (by decide : 1≤2) allZero_nil allZero_nil] at h

theorem boundary (q : ℕ) : run (table o) (pair 1 q) 2=none := by
  have h : (pair 1 q).2 0=false := by apply decide_eq_false;omega
  change (step (table o) (pair 1 q)).bind (step (table o))=none
  unfold step
  rw [h]
  simp [table,pair]

def firstWord (p : ℕ) (l : Bits) := one p (false::false::false::l)
def mid (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::firstWord p l) (false::one q (false::false::r))
def exitZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::one q (false::firstWord p l)) (false::false::r)

theorem leftTest (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go (table o) (testTime p) (pairZ p q l r) (mid p q l r) := by
  have h := primeTest o hp (false::false::l) (one q (false::false::r))
  have := hp.two_le
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (table o) (q+1) (mid p q l r) (trial (q-2) 0 (firstWord p l) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2, by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go (table o) 2 (mid p (e+2) l r)
      (R 1 x (one (e+1) (false::false::r))) := rfl
  have scan := Go.sweepR (show act (table o) 1 true=some (false,true,1) from rfl)
    (e+1) x (false::false::r)
  exact (start.plus scan).time (by omega)

theorem rightTest (p : ℕ) (hq : q.Prime) (l r : Bits) :
    Go (table o) (q+1+testTime q) (mid p q l r) (exitZ p q l r) :=
  (rightEntry o p hq.two_le l r).plus (primeTest o hq (firstWord p l) (false::r))

/-- J1 Q0 P1^n P0 passes over one word and retains its separator. -/
theorem cross (n : ℕ) (hn : 1≤n) (l r : Bits) :
    Go (table o) (n+3) (L 9 (one n (false::l)) (false::r))
      (L 9 l (false::one n (false::r))) := by
  have start : Go (table o) 2 (L 9 (one n (false::l)) (false::r))
      (L 15 (one n (false::l)) (false::r)) := by
    obtain ⟨e,rfl⟩ : ∃ e,n=e+1 := ⟨n-1,by omega⟩
    rfl
  have scan := Go.sweepL (show act (table o) 15 true=some (true,false,15) from rfl)
    n (false::l) (false::r)
  have stop : Go (table o) 1 (L 15 (false::l) (one n (false::r)))
      (L 9 l (false::one n (false::r))) := rfl
  exact ((start.plus scan).plus stop).time (by omega)

theorem fuse (hp : 2≤p) (q : ℕ) (l r : Bits) :
    Go (table o) (p+q+3)
      (L 9 (false::false::l) (false::one p (false::one q (false::true::true::false::false::r))))
      (pairZ (p+q) 2 l r) := by
  obtain ⟨e,rfl⟩ : ∃ e,p=e+2 := ⟨p-2,by omega⟩
  let x := true::true::false::false::false::l
  let t := false::true::true::false::false::r
  let y := false::one q t
  have start : Go (table o) 4 (L 9 (false::false::l) (false::one (e+2) y))
      (R 13 x (one e y)) := rfl
  have scan := Go.sweepR (show act (table o) 13 true=some (false,true,13) from rfl) e x y
  have shift : Go (table o) 1 (R 13 (zero e x) y) (R 1 (zero (e+1) x) (one q t)) := rfl
  have finish := Go.sweepR (show act (table o) 1 true=some (false,true,1) from rfl)
    q (zero (e+1) x) t
  unfold zero at finish
  rw [rep_add,show q+(e+1)=e+2+q-1 by omega] at finish
  exact (((start.plus scan).plus shift).plus finish).time (by omega)

theorem reset (hp : 2≤p) (hq : 2≤q) (l r : Bits) :
    Go (table o) (2*(p+q)+13) (exitZ p q l (false::false::r))
      (pairZ (p+q) 2 l r) := by
  let t := true::true::false::false::r
  have start : Go (table o) 4 (exitZ p q l (false::false::r))
      (L 9 (one q (false::firstWord p l)) (false::t)) := rfl
  have back := cross o q (by omega) (firstWord p l) t
  have front := cross o p (by omega) (false::false::l) (one q (false::t))
  exact (((start.plus back).plus front).plus (fuse o hp q l r)).time (by omega)

def mergeTime (p q : ℕ) := testTime p+(q+1+testTime q)+(2*(p+q)+13)

theorem doubleZ (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (table o) (mergeTime p q) (pairZ p q l (false::false::r)) (pairZ (p+q) 2 l r) :=
  ((leftTest o hp q l _).plus (rightTest o p hq l _)).plus (reset o hp.two_le hq.two_le l r)

theorem merge (hp : p.Prime) (hq : q.Prime) :
    run (table o) (pair p q) (mergeTime p q)=some (pair (p+q) 2) := by
  have h := iterate_sound (doubleZ o hp hq [] [])
  have := hp.two_le
  have := hq.two_le
  rwa [viewPair (by omega : 1≤p) (by omega : 1≤q) allZero_nil (allZero_cons (allZero_cons allZero_nil)),
    viewPair (by omega : 1≤p+q) (by decide : 1≤2) allZero_nil allZero_nil] at h

end TM17.ResetD
#print axioms TM17.ResetD.boot
#print axioms TM17.ResetD.boundary
#print axioms TM17.ResetD.leftTest
#print axioms TM17.ResetD.rightTest
#print axioms TM17.ResetD.reset
#print axioms TM17.ResetD.merge
