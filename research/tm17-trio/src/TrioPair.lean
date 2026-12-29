import TrioBase
/-! Both failed tests and the terminal success configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Trio
open Split (trial)
variable {p q a : ℕ}
/-- Two marked cells at -p-1 and -p, plus the positive interval [1,q]. -/
def pair (p q : ℕ) : Config 17 :=
  (1,fun i : ℤ => decide (i= -(p:ℤ) ∨ i= -(p:ℤ)-1 ∨ (1≤i ∧ i≤(q:ℤ))))

def pairZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 1 (zero (p-1) (true::true::false::false::false::l)) (false::one q (false::false::r))

theorem viewPair (p q : ℕ) (hp : 1≤p) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (pairZ p q l r)=pair p q := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [pair,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep false (p-1) (rep true 2 (zero 3 l)))[j]?.getD false=true ↔ _
    have z : ∀ k, l[k]?.getD false=false := hl
    simp [read_rep,z]
    omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      change (rep true q (zero 2 r))[j]?.getD false=true ↔ _
      have z : ∀ k, r[k]?.getD false=false := hr
      simp [read_rep,z]
      omega

theorem boundary (q : ℕ) : run table (pair 1 q) 2=none := by
  have h : (pair 1 q).2 0=false := by apply decide_eq_false;omega
  change (step table (pair 1 q)).bind (step table)=none
  unfold step
  rw [h]
  simp [table,pair]

def firstWord (p : ℕ) (l : Bits) := one p (false::false::false::l)
def mid (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::firstWord p l) (false::one q (false::false::r))
def exitZ (p q : ℕ) (l r : Bits) : Tape 17 :=
  R 3 (false::one q (false::firstWord p l)) (false::false::r)

theorem leftTest (hp : p.Prime) (q : ℕ) (l r : Bits) :
    Go table (testTime p) (pairZ p q l r) (mid p q l r) := by
  have h := primeTest hp (false::false::l) (one q (false::false::r))
  have := hp.two_le
  unfold trial at h
  rw [show p-2+1=p-1 by omega] at h
  exact h

theorem rightEntry (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go table (q+1) (mid p q l r) (trial (q-2) 0 (firstWord p l) (false::r)) := by
  obtain ⟨e,rfl⟩ : ∃ e,q=e+2 := ⟨q-2, by omega⟩
  let x := true::true::false::firstWord p l
  have start : Go table 2 (mid p (e+2) l r)
      (R 1 x (one (e+1) (false::false::r))) := rfl
  have scan := Go.sweepR (show act table 1 true=some (false,true,1) from rfl)
    (e+1) x (false::false::r)
  exact (start.plus scan).time (by omega)

theorem rightTest (p : ℕ) (hq : q.Prime) (l r : Bits) :
    Go table (q+1+testTime q) (mid p q l r) (exitZ p q l r) :=
  (rightEntry p hq.two_le l r).plus (primeTest hq (firstWord p l) (false::r))

theorem rewind (hp : 2≤p) (bad : ¬p.Prime) (l r : Bits) :
    Run table (trial (p-2) 0 l r) (L 15 l (false::one (p+1) (false::r))) := by
  obtain ⟨a,m,h⟩ := trials (p-2) 0 p (by omega) (by intros;omega) l r
  have := m.zero
  have pos : 1≤a := Nat.pos_of_ne_zero (fun f => bad (this.mp f))
  have low := m.proper
  have start : Go table 2 (gate p a l r)
      (L 16 (one (p-a) (false::l)) (one (a+1) (false::r))) := by
    obtain ⟨k,rfl⟩ : ∃ k,a=k+1 := ⟨a-1,by omega⟩
    rfl
  have scan := Go.sweepL (show act table 16 true=some (true,false,16) from rfl)
    (p-a) (false::l) (one (a+1) (false::r))
  unfold one at scan
  rw [rep_add,show p-a+(a+1)=p+1 by omega] at scan
  have stop : Go table 1 (L 16 (false::l) (one (p+1) (false::r)))
      (L 15 l (false::one (p+1) (false::r))) := by cases l <;> rfl
  exact Run.ofGo (((h.plus start).plus scan).plus stop)

theorem advance (hp : 1≤p) (q : ℕ) (l r : Bits) :
    Go table (p+3)
      (R 9 (false::false::false::l) (one (p+2) (false::one q (false::false::r))))
      (pairZ p (q+1) l r) := by
  obtain ⟨k,rfl⟩ : ∃ k,p=k+1 := ⟨p-1,by omega⟩
  let x := true::true::false::false::false::l
  let y := false::one q (false::false::r)
  have first : Go table 2
      (R 9 (false::false::false::l) (one (k+1+2) y))
      (R 2 x (one (k+1) y)) := rfl
  have scan := Go.sweepR (show act table 2 true=some (false,true,2) from rfl)
    (k+1) x y
  have last : Go table 1 (R 2 (zero (k+1) x) y)
      (pairZ (k+1) (q+1) l r) := rfl
  exact ((first.plus scan).plus last).time (by omega)

theorem left (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    ∃ t, run table (pair p q) t=some (pair (p-1) (q+1)) := by
  obtain ⟨t,g⟩ := rewind hp bad [false,false] (one q [false,false])
  unfold trial at g
  rw [show p-2+1=p-1 by omega,show p+1=p-1+2 by omega] at g
  have a := advance (show 1≤p-1 by omega) q [] []
  have turn : Go table 2
      (L 15 [false,false] (false::one (p-1+2) (false::one q [false,false])))
      (R 9 [false,false,false] (one (p-1+2) (false::one q [false,false]))) := rfl
  have path : Go table _ (pairZ p q [] []) (pairZ (p-1) (q+1) [] []) := (g.plus turn).plus a
  have out := iterate_sound path
  rw [viewPair _ _ (by omega) allZero_nil allZero_nil,
      viewPair _ _ (by omega) allZero_nil allZero_nil] at out
  exact ⟨_,out⟩

theorem right (hp : p.Prime) (big : 3≤p) (hq : 2≤q) (bad : ¬q.Prime) :
    ∃ t, run table (pair p q) t=some (pair (p-2) (q+2)) := by
  have g := (leftTest hp q [] []).plus (rightEntry p hq [] [])
  obtain ⟨t,h⟩ := rewind hq bad (firstWord p []) [false]
  have scan := Go.sweepL (show act table 15 true=some (true,false,15) from rfl)
    p [false,false,false] (false::one (q+1) [false,false])
  let y := false::one (q+1) [false,false]
  have turn : Go table 1 (L 15 [false,false,false] (one p y))
      (R 9 [false,false,false] (one p y)) := rfl
  have a := advance (show 1≤p-2 by omega) (q+1) [] []
  rw [show p-2+2=p by omega] at a
  have out := iterate_sound ((((g.plus h).plus scan).plus turn).plus a)
  rw [viewPair _ _ (by omega) allZero_nil allZero_nil,
      viewPair _ _ (by omega) allZero_nil allZero_nil] at out
  exact ⟨_,out⟩
end TM17.Trio
#print axioms TM17.Trio.left
#print axioms TM17.Trio.right
