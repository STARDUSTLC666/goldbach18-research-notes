import BootRec59
/-! An unbounded correctness theorem for the *finite* predicate recognized by
the erasing table. Neither the tape tails nor the input length are bounded. -/
set_option autoImplicit false
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000
namespace Goldbach18.Port56.Restore59

private theorem wipe (j : ℕ) (l r : Bits) :
    Go tm (2*j) (R 7 l (one (2*j) r)) (R 7 (zero (2*j) l) r) := by
  induction j generalizing l with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    have a : Go tm 2 (R 7 l (one (2*j+2) r))
        (R 7 (false::false::l) (one (2*j) r)) := rfl
    have b := a.plus (ih (false::false::l))
    unfold zero at b
    rw [rep_push,rep_push] at b
    exact b.time (by omega)

private theorem fill (j : ℕ) (l r : Bits) :
    Go tm (3*j) (L 10 (zero (3*j) l) r) (L 10 l (one (3*j) r)) := by
  induction j generalizing r with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    have a : Go tm 3 (L 10 (zero (3*j+3) l) r)
        (L 10 (zero (3*j) l) (true::true::true::r)) := rfl
    have b := a.plus (ih (true::true::true::r))
    unfold one at b
    rw [rep_push,rep_push,rep_push] at b
    exact b.time (by omega)

private def scan (x k : ℕ) (l r : Bits) :=
  R (7 : Fin 18) (one (k+1) (false::l)) (one x (false::r))

private def refuse (n : ℕ) (l r : Bits) :=
  L (15 : Fin 18) l (false::one n (false::r))

private theorem odd (j k : ℕ) (l r : Bits) :
    Run tm (scan (2*j+1) k l r) (refuse (2*j+1+k+1) l r) := by
  let p := one (k+1) (false::l)
  have a := wipe j p (true::false::r)
  unfold one at a
  rw [rep_push] at a
  have b : Go tm 2 (R 7 (zero (2*j) p) (true::false::r))
      (L 11 (zero (2*j+1) p) (false::r)) := rfl
  have c := Go.sweepL (show act tm 11 false=some (true,false,11) from rfl)
    (2*j+1) p (false::r)
  have d : Go tm 1 (L 11 p (one (2*j+1) (false::r)))
      (L 2 (one k (false::l)) (one (2*j+2) (false::r))) := rfl
  have e := Go.sweepL (show act tm 2 true=some (true,false,2) from rfl)
    k (false::l) (one (2*j+2) (false::r))
  unfold one at e
  rw [rep_add,show k+(2*j+2)=2*j+1+k+1 by omega] at e
  have w := Go.stepL (show act tm 2 false=some (false,false,15) from rfl)
    l (one (2*j+1+k+1) (false::r))
  exact Run.ofGo (((((a.plus b).plus c).plus d).plus e).plus w)

private theorem restore {x : ℕ} (he : x%2=0) (k : ℕ) (l r : Bits) :
    Run tm (scan x k l r) (L 10 (zero x (one (k+1) (false::l))) (false::r)) := by
  obtain ⟨j,rfl⟩ : ∃ j, x=2*j := ⟨x/2,by omega⟩
  have a := wipe j (one (k+1) (false::l)) (false::r)
  have b : Go tm 1 (R 7 (zero (2*j) (one (k+1) (false::l))) (false::r))
      (L 10 (zero (2*j) (one (k+1) (false::l))) (false::r)) := rfl
  exact Run.ofGo (a.plus b)

private theorem retry {x : ℕ} (he : x%2=0) (hx : 5≤x) (k : ℕ) (l r : Bits) :
    ∃ y d, 5≤y ∧ y<x ∧ y+d=x ∧ Run tm (scan x k l r) (scan y (k+d) l r) := by
  let p := one (k+1) (false::l)
  have a := restore he k l r
  obtain ⟨j,hj⟩ : ∃ j, x=3*j ∨ x=3*j+1 ∨ x=3*j+2 := ⟨x/3,by omega⟩
  rcases hj with h|h|h
  · subst x
    refine ⟨3*j-1,1,by omega,by omega,by omega,?_⟩
    have b := fill j p (false::r)
    have e : 3*j=3*j-1+1 := by omega
    rw [e] at b
    have c : Go tm 2 (L 10 p (one (3*j-1+1) (false::r)))
        (scan (3*j-1) (k+1) l r) := rfl
    rw [e] at a ⊢
    exact a.trans (Run.ofGo (b.plus c))
  · subst x
    refine ⟨3*j-1,2,by omega,by omega,by omega,?_⟩
    have b := fill j (false::p) (false::r)
    unfold zero at b
    rw [rep_push] at b
    have c : Go tm 1 (L 10 (false::p) (one (3*j) (false::r)))
        (L 12 p (one (3*j+1) (false::r))) := rfl
    have v := a.trans (Run.ofGo (b.plus c))
    rw [show 3*j+1=3*j-1+2 by omega] at v ⊢
    exact v.trans ⟨3,rfl⟩
  · subst x
    refine ⟨3*j,2,by omega,by omega,by omega,?_⟩
    have b := fill j (false::false::p) (false::r)
    unfold zero at b
    rw [rep_push,rep_push] at b
    exact (a.trans (Run.ofGo b)).trans ⟨5,rfl⟩

private theorem reject (x k : ℕ) (hx : 5≤x) (l r : Bits) :
    Run tm (scan x k l r) (refuse (x+k+1) l r) := by
  induction x using Nat.strong_induction_on generalizing k with
  | ind x ih =>
    by_cases he : x%2=0
    · obtain ⟨y,d,lo,lt,e,t⟩ := retry he hx k l r
      have b := ih y lt (k+d) lo
      rw [show y+(k+d)+1=x+k+1 by omega] at b
      exact t.trans b
    obtain ⟨j,rfl⟩ : ∃ j, x=2*j+1 := ⟨x/2,by omega⟩
    exact odd j k l r

def small (n : ℕ) := n=2 ∨ n=3 ∨ n=5 ∨ n=7

theorem filter : Test rows small := by
  constructor
  · intro a l r h
    unfold small at h
    have : a=0 ∨ a=1 ∨ a=3 ∨ a=5 := by omega
    rcases this with h|h|h|h <;> subst a
    · exact ⟨1,rfl⟩
    · exact ⟨4,rfl⟩
    · exact ⟨12,rfl⟩
    · exact ⟨24,rfl⟩
  · intro a l r h
    unfold small at h
    have : a=2 ∨ a=4 ∨ 6≤a := by omega
    rcases this with h|h|h
    · subst a
      exact ⟨9,rfl⟩
    · subst a
      exact ⟨13,rfl⟩
    obtain ⟨x,rfl⟩ : ∃ x, a=x+1 := ⟨a-1,by omega⟩
    have w : Go tm 1 (start (x+1) l r) (scan x 3 l r) := rfl
    exact (Run.ofGo w).trans (reject x 3 (by omega) l r)

theorem behavior (p q : ℕ) (hp : 2≤p) (hq : 2≤q) :
    (small p ∧ small q → grows rows p q) ∧
    (¬(small p ∧ small q) → drops rows p q) :=
  filter.updates p q hp hq

theorem exactAtTwo (q : ℕ) (hq : 2≤q) : grows rows 2 q ↔ small q := by
  have t := behavior 2 q le_rfl hq
  constructor
  · intro y
    by_contra n
    exact filter.progress.exclusive hq ⟨y,t.2 (fun h => n h.2)⟩
  intro s
  exact t.1 ⟨Or.inl rfl,s⟩

end Goldbach18.Port56.Restore59
#print axioms Goldbach18.Port56.Restore59.filter
#print axioms Goldbach18.Port56.Restore59.behavior
#print axioms Goldbach18.Port56.Restore59.exactAtTwo
