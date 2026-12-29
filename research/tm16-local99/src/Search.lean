import Bridge
/-! Odd and even interval search, adapted from the accepted descent. -/
set_option autoImplicit false
namespace TM16.Bridge
open ZeroStart S

def Window (n p : Nat) : Prop :=
  ∃ i j : Nat, 3 ≤ i ∧ i ≤ p ∧ i.Prime ∧ j.Prime ∧ i+j=n

def Found (n p : Nat) (l r : Bits) (x : Zipper S) :=
  (¬ Window n p ∧ Path watch x (settle 0 (n-3) l r)) ∨
  (∃ i j : Nat, 3 ≤ i ∧ i ≤ p ∧ i.Prime ∧ j.Prime ∧ i+j=n ∧
    Path watch x (yes i j l r))

theorem Found.pull {n p : Nat} {l r : Bits} {x y : Zipper S}
    (h : Found n p l r y) (go : Path watch x y) : Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨no,go.trans st⟩
  · exact Or.inr ⟨i,j,lo,hi,u,v,t,go.trans fin⟩

theorem Found.widen {n a p : Nat} {l r : Bits} {x : Zipper S}
    (h : Found n a l r x) (le : a ≤ p) (ok : Window n p → Window n a) :
    Found n p l r x := by
  rcases h with ⟨no,st⟩|⟨i,j,lo,hi,u,v,t,fin⟩
  · exact Or.inl ⟨mt ok no,st⟩
  · exact Or.inr ⟨i,j,lo,hi.trans le,u,v,t,fin⟩

theorem sweep (n p q : Nat) (l r : Bits) (lo : 3 ≤ p) (hi : 2 ≤ q) (sz : p+q=n) :
    Found n p l r (point p q l r) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    obtain ⟨a,s,hit,left,start⟩ := leftTrial p q l r (by omega)
    apply Found.pull _ start
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have back := leftBack s a (p-3) (q-1) l r (by omega) (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      apply Found.pull _ back
      apply (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)).widen (by omega)
      rintro ⟨i,j,x,y,u,v,t⟩
      have neq : i ≠ p := by rintro rfl; exact np u
      exact ⟨i,j,x,by omega,u,v,t⟩
    | zero =>
      have lp := hit.prime.mpr rfl
      have test := positive s (q-2) l r
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply Found.pull _ test
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) (false::l)) r (by omega) (by omega)
      change Path watch (other p q l r) (flag z b (block (p-1) (false::l)) r) at run
      apply Found.pull _ run
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [show z=q-1 by omega]
        exact Or.inr ⟨p,q,lo,le_rfl,lp,rp,sz,ZeroStart.Path.refl _ _⟩
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have back := rightBack z b (p-3) q l r right
        rw [show p-3+2=p-1 by omega] at back
        apply Found.pull _ back
        have miss (i j : ℕ) (pr : j.Prime) (eq : i+j=n) : i ≠ p := by
          intro h
          exact np ((show j=q by omega) ▸ pr)
        by_cases last : p = 3
        · rw [last,show q=n-3 by omega]
          refine Or.inl ⟨?_,ZeroStart.Path.refl _ _⟩
          rintro ⟨i,j,x,y,u,v,t⟩
          exact miss i j v t (by omega)
        have parity := odd_or_two' lp
        have h5 : 5 ≤ p := by omega
        rw [show p-3=(p-4)+1 by omega]
        apply Found.pull _ (next (p-4) q _ _)
        rw [show p-4+2=p-2 by omega]
        apply (ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)).widen (by omega)
        rintro ⟨i,j,x,y,u,v,t⟩
        have diff := miss i j v t
        have par := odd_or_two' u
        exact ⟨i,j,x,by omega,u,v,t⟩

end TM16.Bridge
#print axioms TM16.Bridge.sweep
