import ShiftSeed
/-! R94. A trace certificate for the first visit to E0.
The trial rules, left fallback and rise proofs below specialize
ShiftCore and ShiftPair to the table with this one action omitted. -/
set_option autoImplicit false
set_option maxHeartbeats 6500000
set_option maxRecDepth 10000
namespace TM17.Shift.Cut
open Split (mark Marker testTime trialCost)

def silent : Machine 17 := fun s =>
  if s=4 then (none,(table s).2) else table s

private theorem rules : QueueColor.Rules code labels silent := by constructor <;> rfl
variable {n a p q : ℕ}

private theorem test (hn : 2≤n) (l r : Bits) :
    Marker n (mark n) ∧ Go silent (testTime n) (entry n l r) (gate n (mark n) l r) := by
  have h := QueueColor.test rules hn l r
  unfold entry
  rw [show n-1=n-2+1 by omega]
  exact h

private theorem prime (hn : n.Prime) (l r : Bits) :
    Go silent (testTime n) (entry n l r) (gate n 0 l r) := by
  obtain ⟨h,g⟩ := test hn.two_le l r
  rw [h.zero.mpr hn] at g
  exact g

private theorem rewind (ha : 0<a) (le : a≤n) (l r : Bits) :
    Go silent (rewindTime n a) (gate n a l r)
      (L 14 (true::l) (field n r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,a=i+1 := ⟨a-1,by omega⟩
  let m := n-(i+1)+1
  let y := one (i+1) (false::r)
  have u : Go silent 1 (gate n (i+1) l r)
      (L 14 (zero m (true::l)) y) := rfl
  have v := Go.sweepL (show act silent 14 false=some (true,false,14) from rfl)
    m (true::l) y
  unfold y one at v
  rw [rep_add,show m+(i+1)=n+1 by unfold m;omega] at v
  exact (u.plus v).time (by unfold rewindTime m;omega)

private theorem launch (hn : 2≤n) (l r : Bits) :
    Go silent (n+5) (home n l r) (entry (n-1) (true::l) (true::r)) := by
  obtain ⟨i,rfl⟩ : ∃ i,n=i+2 := ⟨n-2,by omega⟩
  let x := false::true::false::true::true::l
  let y := false::r
  have u : Go silent 6 (home (i+2) l r) (R 16 x (one i y)) := rfl
  have v := Go.sweepR (show act silent 16 true=some (false,true,16) from rfl)
    i x y
  unfold x at v
  rw [rep_push] at v
  have t : Go silent 1 (R 16 (zero (i+1) (true::false::true::true::l)) y)
      (entry (i+2-1) (true::l) (true::r)) := rfl
  exact ((u.plus v).plus t).time (by omega)

private theorem rightLaunch (hp : 1≤p) (hq : 1≤q) (l r : Bits) :
    Go silent (q+3) (gate p 0 (true::l) (one q (false::r))) (entry q (stack (p-1) l) r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  obtain ⟨j,rfl⟩ : ∃ j,p=j+1 := ⟨p-1,by omega⟩
  let x := true::false::true::stack j l
  let y := false::r
  have u : Go silent 4 (gate (j+1) 0 (true::l) (one (i+1) (false::r))) (R 1 x (one i y)) := rfl
  have v := Go.sweepR (show act silent 1 true=some (false,true,1) from rfl) i x y
  exact (u.plus v).time (by omega)

private theorem failLeft (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) (l r : Bits) :
    Go silent (leftTime p) (point p q l r) (point (p-1) (q+1) l r) := by
  obtain ⟨ha,bd⟩ := positive hp bad
  have t := (test hp (true::l) (one q (false::r))).2
  exact (t.plus (rewind ha bd _ _)).plus (launch hp l _)

private theorem toRight (hp : p.Prime) (hq : 1≤q) (l r : Bits) :
    Go silent (testTime p+(q+3)) (point p q l r) (entry q (stack (p-1) l) r) :=
  (prime hp _ _).plus (rightLaunch (Nat.le_trans (by decide) hp.two_le) hq l r)

private theorem both (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go silent (bothTime p q) (point p q l r) (signal p q l r) :=
  (toRight hp (Nat.le_trans (by decide) hq.two_le) l r).plus (prime hq _ _)

private theorem join (p : ℕ) (hq : 1≤q) (l r : Bits) :
    Go silent 7 (signal p q l (more r)) (joined p q l r) := by
  obtain ⟨i,rfl⟩ : ∃ i,q=i+1 := ⟨q-1,by omega⟩
  rfl


private theorem bounded (hp : 1≤p) (hq : 1≤q) (l r : Bits) :
    ∃ x, Factor (p+q) q x ∧
      Go silent (trialCost (q-1) (p-1)) (joined p q l r)
        (gate (p+q) x (true::l) (true::true::false::r)) := by
  obtain ⟨x,⟨dv,b,m⟩,g⟩ := QueueColor.bounded rules (q-1) (p-1)
    (p+q) (by omega) (true::l) (true::true::false::r)
  exact ⟨x,⟨dv,by omega,fun d lo hi => m _ lo (by omega)⟩,g⟩

private theorem riseAt {x : ℕ} (hp : p.Prime) (hq : q.Prime) (pos : 0<x)
    (hx : Factor (p+q) q x) (l r : Bits) :
    Go silent (riseTime p q x) (point p q l (more r)) (point (p+q-1) 3 l r) := by
  have sp := hp.two_le
  have sq := hq.two_le
  obtain ⟨y,hy,g⟩ := bounded (by omega : 1≤p) (by omega : 1≤q) l r
  have same : x=y := by
    rcases lt_trichotomy x y with lt|eq|gt
    · exact (hx.2.2 (y+1) (by omega) hy.2.1 hy.1).elim
    · exact eq
    exact (hy.2.2 (x+1) (by omega) hx.2.1 hx.1).elim
  subst y
  have path := ((both hp hq l (more r)).plus (join p (by omega) l r)).plus g
  have b := hx.2.1
  have h := path.plus (rewind pos (by omega : x≤p+q) _ _)
  exact h.plus (launch (by omega : 2≤p+q) _ _)


theorem start : Go silent 474 (point 3 3 [] (zero 4 [])) (point 7 3 [] []) := by
  unfold Go
  decide +kernel
theorem startTwo : Go silent 576 init (point 7 3 [] []) := by
  unfold Go
  decide +kernel

def stop := L (k:=17) 4 (stack 88 []) (false::field 9 [])
theorem arrive : Go silent 407082 (point 89 9 [] []) stop := by
  have a := (toRight (p:=89) (q:=9) (by decide) (by decide) [] []).plus
    (test (n:=9) (by decide) _ _).2
  have b := a.plus (rewind (a:=mark 9) (n:=9) (by decide +kernel)
    (by decide +kernel) (stack 88 []) [])
  have c : Go silent 1 (L 14 (true::stack 88 []) (field 9 [])) stop := rfl
  exact (b.plus c).time (by decide +kernel)

private theorem pad (p q n : ℕ) : view (point p q [] (zero n []))=view (point p q [] []) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one q (false::zero n []))[j]?.getD false=(one q [false])[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      rw [read_rep,read_rep]
      have a : (false::zero n [])[j-q]?.getD false=false := allZero_zero (n+1) allZero_nil (j-q)
      have b : [false][j-q]?.getD false=false := allZero_zero 1 allZero_nil (j-q)
      rw [a,b]

private def most (n : ℕ) : ℕ → ℕ
  | 0 => 0
  | q+1 => if q+1 ∣ n then q else most n q

def valid : ℕ → ℕ → ℕ → ℕ → Bool
  | 0,p,q,t => decide (p=89 ∧ q=9 ∧ t=0)
  | k+1,p,q,t =>
    if p.Prime then
      let x := most (p+q) q
      let a := riseTime p q x
      decide (q.Prime ∧ 0<x ∧ x+1 ∣ p+q ∧ x+1≤q ∧
          (∀ d : Fin (q+1), x+1<d.val → ¬d.val ∣ p+q) ∧ a≤t) &&
        valid k (p+q-1) 3 (t-a)
    else decide (2≤p ∧ leftTime p≤t) && valid k (p-1) (q+1) (t-leftTime p)

theorem path {k t : ℕ} (h : valid k p q t=true) :
    run silent (view (point p q [] [])) t=some (view (point 89 9 [] [])) := by
  induction k generalizing p q t with
  | zero =>
    rw [valid,decide_eq_true_eq] at h
    rcases h with ⟨rfl,rfl,rfl⟩
    rfl
  | succ k ih =>
    rw [valid] at h
    split at h
    · rename_i hp
      dsimp only at h
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨hq,pos,dvd,le,m,b⟩,v⟩ := h
      let x := most (p+q) q
      have f : Factor (p+q) q x := ⟨dvd,le,fun d lo hi => m ⟨d,by omega⟩ lo⟩
      have g := iterate_sound (riseAt hp hq pos f [] [])
      rw [show more []=zero 2 [] by rfl,pad] at g
      rw [←Nat.add_sub_of_le b,run_add,g]
      exact ih v
    · rename_i hp
      rw [Bool.and_eq_true,decide_eq_true_eq] at h
      obtain ⟨⟨big,b⟩,v⟩ := h
      rw [←Nat.add_sub_of_le b,run_add,iterate_sound (failLeft big hp q [] [])]
      exact ih v

set_option maxHeartbeats 42000000 in
theorem certificate : valid 112 7 3 11472708=true := by decide +kernel

private theorem concat {x y z : Config 17} {a b t : ℕ}
    (h : run silent x a=some y) (g : run silent y b=some z) (e : a+b=t) :
    run silent x t=some z := by
  rw [←e,run_add,h]
  exact g

private theorem endRun :
    run silent (view (point 7 3 [] [])) 11879790=some (view stop) :=
  concat (path certificate) (iterate_sound arrive) (by decide)

theorem onSeed : run silent (seed []) 11880264=some (view stop) := by
  have g := iterate_sound start
  rw [pad] at g
  exact concat g endRun (by decide)

theorem onTwo : run silent two 11880366=some (view stop) := by
  have g := iterate_sound startTwo
  rw [initial] at g
  exact concat g endRun (by decide)
end TM17.Shift.Cut
#print axioms TM17.Shift.Cut.onSeed
#print axioms TM17.Shift.Cut.onTwo
