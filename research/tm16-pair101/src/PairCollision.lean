import PairSummary
/-! A missing fourth guard makes a failed left test rewind through
both stored primes of the preceding row. The new target is one less
than their sum. Both summands stay above two. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM101.Row
open ZeroStart S

theorem oddExhaust (n p q : ℕ) (l r : Bits)
    (lo : 3 ≤ p) (hi : 3 ≤ q) (sz : p+q=n) (odd : n%2=1) :
    ZeroStart.Path (tick prog) (point p q l r) (settle 0 (n-3) l r) := by
  induction p using Nat.strongRecOn generalizing q with
  | ind p ih =>
    obtain ⟨a,s,hit,left,st⟩ := fullTrial core p (p-2) 0
      (false::l) (block (q-1) r) (by omega) (by omega)
    change ZeroStart.Path (tick prog) (point p q l r) (flag s a (false::l) (block (q-1) r)) at st
    apply st.trans
    cases a with
    | succ a =>
      have np : ¬p.Prime := mt hit.prime.mp (by omega)
      have enough : 4 ≤ p := by
        by_contra h
        exact np ((show p=3 by omega) ▸ (by decide : Nat.Prime 3))
      have path := leftBack s a (p-3) (q-1) l r (by omega)
      rw [show p-3+2=p-1 by omega,show q-1+2=q+1 by omega] at path
      exact path.trans (ih (p-1) (by omega) (q+1) (by omega) (by omega) (by omega))
    | zero =>
      have lp := hit.prime.mpr rfl
      have parity := odd_or_two' lp
      have test := positive s (q-2) l r
      rw [show q-2+1=q-1 by omega,show s+1=p by omega,show q-2+2=q by omega] at test
      apply test.trans
      obtain ⟨b,z,hb,right,run⟩ := fullTrial core q (q-2) 0
        (block (p-1) (false::l)) r (by omega) (by omega)
      change ZeroStart.Path (tick prog) (other p q l r) (flag z b (block (p-1) (false::l)) r) at run
      apply run.trans
      cases b with
      | zero =>
        have rp := odd_or_two' (hb.prime.mpr rfl)
        omega
      | succ b =>
        have path := rightBack z b (p-3) q l r right
        rw [show p-3+2=p-1 by omega] at path
        apply path.trans
        by_cases last : p=3
        · rw [last,show q=n-3 by omega]
          exact ZeroStart.Path.refl _ _
        have atLeast : 5 ≤ p := by omega
        rw [show p-3=(p-4)+1 by omega]
        apply (next (p-4) q _ _).trans
        rw [show p-4+2=p-2 by omega]
        exact ih (p-2) (by omega) (q+2) (by omega) (by omega) (by omega)

theorem past (k : ℕ) (l r : Bits) :
    ZeroStart.Path (tick prog) (slider 0 (false::block (k+2) l) r)
      (slider 0 (false::l) (block (k+2) r)) := by
  have path := slide (k+1) (false::l) (true::false::r)
  change ZeroStart.Path (tick prog) ⟨Q,block (k+1) l,false::true::false::r⟩
    (slider 0 (false::l) (pad true (k+1) (true::false::r))) at path
  rw [pad_append] at path
  unfold block
  rw [pad_s true (k+1)]
  apply (left1 (show prog Q false = some (false,false,E) from rfl) _ _).trans
  apply (left1 (show prog E false = some (false,false,J) from rfl) _ _).trans
  apply (right1 (show prog J true = some (false,true,P) from rfl) _ _).trans
  exact (left1 (show prog P false = some (true,false,Q) from rfl) _ _).trans path

def history (p q : ℕ) (l : Bits) := block (q-1) (block (p-1) (false::l))

theorem collision (p q : ℕ) (l r : Bits)
    (hp : p%2=1) (hq : q%2=1) (lp : 3≤p) (lq : 3≤q) :
    ZeroStart.Path (tick prog) (slider 0 (false::history p q l) r)
      (settle 0 (p+q-4) l r) := by
  have u := past (q-3) (block (p-1) (false::l)) r
  rw [show q-3+2=q-1 by omega] at u
  apply u.trans
  have v := past (p-3) (false::l) (block (q-1) r)
  rw [show p-3+2=p-1 by omega] at v
  apply v.trans
  have w := load (p-3) (q-1) l r
  rw [show p-3+2=p-1 by omega] at w
  apply w.trans
  by_cases e : p=3
  · rw [e,show 3+q-4=q-1 by omega]
    exact ZeroStart.Path.refl _ _
  rw [show p-3=p-4+1 by omega]
  apply (next (p-4) (q-1) _ _).trans
  rw [show p+q-4=p+q-1-3 by omega]
  exact oddExhaust (p+q-1) _ _ _ _ (by omega) (by omega) (by omega) (by omega)

end TM101.Row
#print axioms TM101.Row.collision
