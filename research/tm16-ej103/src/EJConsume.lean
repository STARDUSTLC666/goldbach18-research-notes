import EJPop
/-! Arbitrary right data consumed one block at a time. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ

def Land (x : Frame) : Prop :=
  ∃ c l, (c=5 ∨ c=10) ∧ ZeroStart.Path step x (row c l)

theorem pull {x y : Zipper S} (p : Runs x y) (h : Land (view y)) : Land (view x) := by
  obtain ⟨c,l,hc,w⟩ := h
  exact ⟨c,l,hc,(liftPath p).trans w⟩

theorem safe {x : Zipper S} (h : Land (view x)) : Escapes (view x) := by
  have b : LeftBound (view x) x.back.length := by
    intro i hi
    change x.back.getD i false = false
    simp [List.getD,List.getElem?_eq_none hi]
  obtain ⟨c,l,hc,w⟩ := h
  rcases hc with rfl|rfl
  · exact escape (c:=5) (w:=6) (by omega) (by omega) oddLap b w
  · exact escape (c:=10) (w:=88) (by omega) (by omega) oneLap b w

theorem rowLand (p : ℕ) (l : Bits) (big : 3 ≤ p) :
    Land (view (point p 2 l [])) := by
  have eq : view (point p 2 l []) = row (p+2) l := rfl
  rw [eq]
  by_cases ev : (p+2)%2=0
  · obtain ⟨r,path⟩ := absorbed (n:=p+2) ⟨by omega,ev⟩ l
    exact ⟨10,r,Or.inr rfl,path⟩
  · obtain ⟨r,path⟩ := oddAbsorbed (p+2) l (by omega) (by omega)
    exact ⟨5,r,Or.inl rfl,path⟩

/-- A negative flag emitted by a true trial has at least three data
bits. A partial entry to the divider will be handled separately. -/
def Guard (s a : ℕ) := 1 ≤ s ∧ (a=0 ∨ 3 ≤ s+a)

theorem single (n : ℕ) (l r : Bits) (big : 2 ≤ n) :
    ∃ s a, Guard s a ∧ Runs (trial marks code (n-2) 0 l r) (flag s a l r) := by
  obtain ⟨a,s,hit,sz,p⟩ := fullTrial core n (n-2) 0 l r (by omega) (by omega)
  have lt := hit.2.1
  have v : a=0 ∨ 3 ≤ s+a := by
    by_cases le : n ≤ 3
    · have np : n.Prime := by
        have : n=2 ∨ n=3 := by omega
        rcases this with rfl|rfl <;> decide
      have := hit.prime.mp np
      omega
    omega
  exact ⟨s,a,⟨by omega,v⟩,p⟩

theorem two (p q : ℕ) (l r : Bits) (hp : 2 ≤ p) (hq : 2 ≤ q) :
    ∃ s a m, Guard s a ∧ Runs (point p q l r) (flag s a m r) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    obtain ⟨b,z,hit,eq,run⟩ := fullTrial core p (p-2) 0 l (block (q-1) r) (by omega) (by omega)
    change Runs (point p q l r) (flag z b l (block (q-1) r)) at run
    cases b with
    | zero =>
      have swap := positive z (q-2) l r
      rw [show q-2+1=q-1 by omega,show q-2+2=q by omega,show z+1=p by omega] at swap
      obtain ⟨x,y,g,go⟩ := single q (block (p-1) l) r hq
      exact ⟨x,y,_,g,(run.trans swap).trans go⟩
    | succ b =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have low : 4 ≤ p := by
        by_contra no
        have : p=2 ∨ p=3 := by omega
        rcases this with rfl|rfl <;> exact np (by decide)
      have back := leftBack z b (p-3) (q-1) l r (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      obtain ⟨x,y,m,g,go⟩ := ih (p-1) (by omega) (q+1) (by omega) (by omega)
      exact ⟨x,y,m,g,(run.trans back).trans go⟩

theorem drain (s : ℕ) (l : Bits) (sl : 1 ≤ s) :
    Land (view (flag s 0 l [])) := by
  induction h : l.length using Nat.strongRecOn generalizing s l with
  | ind n ih =>
    obtain ⟨k,t,w,_,lt⟩ := uncons l
    rw [flagEq s 0 w (show SameBits [] [false] from (SameBits.zeros 1).symm)]
    apply pull (pop s k t [])
    unfold outS outA
    by_cases ev : k%2=0
    · rw [ite_eq_left ev,ite_eq_left ev]
      rw [flagEq _ _ (SameBits.refl t) (show SameBits [] (block 0 []) from (SameBits.zeros 1).symm)]
      exact pull (leftBack (s+k+1) 0 (s+k) 0 t [] (by omega)) (rowLand _ _ (by omega))
    · rw [ite_eq_right ev,ite_eq_right ev]
      have nz : l ≠ [] := by
        intro eq
        rw [eq] at w
        have value := w 0
        cases k with
        | zero => omega
        | succ k =>
          unfold block at value
          rw [pad_s] at value
          contradiction
      exact ih t.length (by have := lt nz;omega) _ t (by omega) rfl

theorem guarded (s a : ℕ) (l r : Bits) (g : Guard s a) :
    Land (view (flag s a l r)) := by
  induction h : r.length using Nat.strongRecOn generalizing s a l r with
  | ind n ih =>
    rcases g with ⟨sl,large⟩
    by_cases nil : r=[]
    · subst r
      cases a with
      | zero => exact drain s l sl
      | succ a =>
        rw [flagEq _ _ (SameBits.refl l) (show SameBits [] (block 0 []) from (SameBits.zeros 1).symm)]
        exact pull (leftBack s a (s+a-1) 0 l [] (by omega)) (rowLand _ _ (by omega))
    obtain ⟨k,t,w,_,lt⟩ := uncons r
    have less : t.length < n := by have := lt nil;omega
    rw [flagEq _ _ (SameBits.refl l) w]
    cases a with
    | succ a =>
      apply pull (leftBack s a (s+a-1) k l t (by omega))
      obtain ⟨x,y,m,b,go⟩ := two (s+a-1+2) (k+2) l t (by omega) (by omega)
      exact pull go (ih t.length less x y m t b rfl)
    | zero =>
      cases k with
      | succ k =>
        apply pull (positive s k l t)
        obtain ⟨x,y,b,go⟩ := single (k+2) (block s l) t (by omega)
        exact pull go (ih t.length less x y _ t b rfl)
      | zero =>
        obtain ⟨i,m,a,_,_⟩ := uncons l
        rw [flagEq _ _ a (SameBits.refl _)]
        apply pull (pop s i m t)
        apply ih t.length less _ _ m t _ rfl
        unfold Guard outS outA
        split <;> omega

theorem terminal (s a : ℕ) (l r : Bits) (sl : 1 ≤ s) :
    Land (view (flag s a l r)) := by
  cases a with
  | zero => exact guarded s 0 l r ⟨sl,Or.inl rfl⟩
  | succ a =>
    obtain ⟨k,t,w,_,_⟩ := uncons r
    rw [flagEq _ _ (SameBits.refl l) w]
    apply pull (leftBack s a (s+a-1) k l t (by omega))
    obtain ⟨x,y,m,b,go⟩ := two (s+a-1+2) (k+2) l t (by omega) (by omega)
    exact pull go (guarded x y m t b)

end TM103.Stack
#print axioms TM103.Stack.terminal
