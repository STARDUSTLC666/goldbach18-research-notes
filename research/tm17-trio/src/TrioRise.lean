import TrioPair
/-! A successful pair starts successive trial passes with divisor 1.
Each pass adds two cells to the right block. The passes do not test
primality of the new block. -/
set_option autoImplicit false
set_option maxHeartbeats 2000000
namespace TM17.Trio
variable {p q : ℕ}

theorem tailCount (s t : ℕ) (l r : Bits) :
    ∃ k, Go table k (counter 0 0 s t l r) (counter 0 0 (s+t) 0 l r) := by
  induction t generalizing s with
  | zero => exact ⟨0,rfl⟩
  | succ t ih =>
    obtain ⟨k,h⟩ := ih (s+1)
    rw [show s+(t+1)=s+1+t by omega]
    exact ⟨_,(wrap 0 s t l r).plus h⟩

theorem swell (p : ℕ) (hq : 1≤q) (l r : Bits) :
    ∃ t, 0<t ∧ Go table t (exitZ p q l (false::false::r)) (exitZ p (q+2) l r) := by
  obtain ⟨m,rfl⟩ : ∃ m,q=m+1 := ⟨q-1, by omega⟩
  let x := firstWord p l
  let y := false::r
  have start : Go table 5 (exitZ p (m+1) l (false::false::r))
      (counter 0 0 2 m x y) := by cases m <;> rfl
  obtain ⟨u,g⟩ := tailCount 2 m x y
  have h := found 0 (2+m) x y
  rw [show 0+(2+m)+1=m+1+2 by omega] at h
  exact ⟨_,by omega,(start.plus g).plus h⟩

def out (p q : ℕ) := view (exitZ p q [] [])

theorem pad (p q : ℕ) :
    view (exitZ p q [] [false,false])=out p q := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change [false,false,false][j]?.getD false=[false][j]?.getD false
      exact ((allZero_zero 3 allZero_nil) j).trans ((allZero_zero 1 allZero_nil) j).symm

theorem grow (p : ℕ) (hq : 1≤q) (k : ℕ) :
    ∃ t, k≤t ∧ run table (out p q) t=some (out p (q+2*k)) := by
  induction k with
  | zero => exact ⟨0,by omega,rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,g⟩ := ih
    obtain ⟨v,hv,h⟩ := swell p (show 1≤q+2*k by omega) [] []
    have f := iterate_sound h
    rw [pad] at f
    refine ⟨u+v, by omega, ?_⟩
    rw [run_add,g,show q+2*(k+1)=q+2*k+2 by omega]
    exact f

def Dies (c : Config 17) := ∃ t, run table c t=none

theorem detected {x y : Config 17} {t : ℕ} (h : run table x t=some y) :
    Dies x ↔ Dies y := by
  constructor
  · rintro ⟨u,f⟩
    refine ⟨u,?_⟩
    have g : run table x (t+u)=none := by rw [Nat.add_comm,run_add,f]; rfl
    rw [run_add,h] at g
    exact g
  rintro ⟨u,f⟩
  exact ⟨t+u,by rw [run_add,h];exact f⟩

theorem survive (hp : p.Prime) (hq : q.Prime) : ¬Dies (pair p q) := by
  have f := iterate_sound ((leftTest hp q [] []).plus (rightTest p hq [] []))
  rw [viewPair _ _ (by have := hp.two_le;omega) allZero_nil allZero_nil] at f
  rw [detected f]
  rintro ⟨k,h⟩
  obtain ⟨t,le,g⟩ := grow p (show 1≤q by have := hq.two_le;omega) k
  unfold out at g
  rw [show t=k+(t-k) by omega,run_add,h] at g
  contradiction

end TM17.Trio
#print axioms TM17.Trio.grow
#print axioms TM17.Trio.survive
