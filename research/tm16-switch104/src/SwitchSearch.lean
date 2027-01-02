import SwitchCore
/-! Descent adapted from ZeroStart.Glory with maximal first prime,
a new terminal pair and no parity assumption. -/
set_option autoImplicit false
namespace TM104.Switch
open ZeroStart
def Covered (n p : Nat) : Prop :=
  ∀ i j : Nat, i.Prime → j.Prime → i+j=n → 3 ≤ i → i ≤ p

theorem lower {n p q : Nat} (ok : Covered n p)
    (sum : p+q=n) (no : ¬(p.Prime ∧ q.Prime)) : Covered n (p-1) := by
  intro i j a b total low
  have := ok i j a b total low
  by_cases eq : i=p
  · exact False.elim (no ⟨eq ▸ a,(show j=q by omega) ▸ b⟩)
  omega

theorem jump {n p : Nat} (ok : Covered n (p-1)) (hp : p.Prime) (lo : 5 ≤ p) :
    Covered n (p-2) := by
  intro i j a b total low
  have := ok i j a b total low
  have ip := odd_or_two' a
  have pp := odd_or_two' hp
  omega

def Outcome (n : Nat) (l r : Bits) (x : Zipper S) :=
  (¬ HasPair n ∧ ZeroStart.Path (tick prog) x (settle 0 (n-3) l (pad false 2 r))) ∨
  (∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n ∧ 3 ≤ p ∧ Covered n p ∧
    ZeroStart.Path (tick prog) x (printPair p q l (pad false 2 r)))

theorem Outcome.pull {n : Nat} {l r : Bits} {x y : Zipper S}
    (h : Outcome n l r y) (path : ZeroStart.Path (tick prog) x y) : Outcome n l r x := by
  rcases h with ⟨no,st⟩|⟨p,q,a,b,e,u,c,hd⟩
  · exact Or.inl ⟨no,path.trans st⟩
  exact Or.inr ⟨p,q,a,b,e,u,c,path.trans hd⟩

theorem descend (n p q : Nat) (l r : Bits) (_big : 5 ≤ n)
    (lo : 3 ≤ p) (hi : 2 ≤ q) (sz : p+q=n) (unseen : Covered n p) :
    Outcome n l r (point p q l (pad false 2 r)) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    let tail := pad false 2 r
    obtain ⟨a,s,hit,left,start⟩ := fullTrial core p (p-2) 0
      (false::l) (block (q-1) tail) (by omega) (by omega)
    change ZeroStart.Path (tick prog) (point p q l (pad false 2 r)) (flag s a (false::l) (block (q-1) tail)) at start
    apply Outcome.pull _ start
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have back := leftBack s a (p-3) (q-1) l tail (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at back
      exact Outcome.pull (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega)
        (lower unseen sz (fun t => np t.1))) back
    | zero =>
      have lp := hit.prime.mpr rfl
      have test := positive s (q-2) l tail
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply Outcome.pull _ test
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) (false::l)) tail (by omega) (by omega)
      change ZeroStart.Path (tick prog) (other p q l tail) (flag z b (block (p-1) (false::l)) tail) at run
      apply Outcome.pull _ run
      cases b with
      | zero =>
        have rp := hb.prime.mpr rfl
        rw [show z=q-1 by omega]
        right
        exact ⟨p,q,lp,rp,sz,lo,unseen,emit p q l (pad false 2 r)⟩
      | succ b =>
        have np : ¬q.Prime := mt hb.prime.mp (by omega)
        have reduced := lower unseen sz (fun t => np t.2)
        have back := rightBack z b (p-3) q l tail right
        rw [show p-3+2=p-1 by omega] at back
        apply Outcome.pull _ back
        by_cases last : p = 3
        · rw [last,show q=n-3 by omega]
          left
          refine ⟨?_,ZeroStart.Path.refl _ _⟩
          rintro ⟨i,j,ip,jp,e⟩
          by_cases low : 3 ≤ i
          · have high := reduced _ _ ip jp e low
            omega
          · have high := reduced j i jp ip (by omega) (by omega)
            omega
        have parity := odd_or_two' lp
        have atLeast : 5 ≤ p := by omega
        rw [show p-3=(p-4)+1 by omega]
        apply Outcome.pull _ (next (p-4) q _ _)
        rw [show p-4+2=p-2 by omega]
        exact ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)
          (jump reduced lp atLeast)


theorem row (n : Nat) (l r : Bits) (big : 5 ≤ n) :
    Outcome n l r (point (n-2) 2 l (pad false 2 r)) := by
  refine descend n (n-2) 2 l r big (by omega) (by omega) (by omega) ?_
  intro i j ip jp e _
  have := jp.two_le
  omega

theorem maxFirst {n p : ℕ} (hi : 3 ≤ p) (c : Covered n p) (a : ℕ) (b : ℕ)
    (pa : a.Prime) (pb : b.Prime) (eq : a+b=n) : a≤p := by
  by_cases h : 3 ≤ a
  · exact c a b pa pb eq h
  · omega
end TM104.Switch
#print axioms TM104.Switch.row
