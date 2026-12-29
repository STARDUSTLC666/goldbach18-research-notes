import PairDescent
/-! A two-marker launch for arbitrary rows and a one-marker conditional launch. -/
set_option autoImplicit false
namespace TM101.Row
open ZeroStart S

def start (n q : ℕ) : Zipper S :=
  ⟨N,[false,false,false,false],pad false (n-q-2) (true::false::block (q-1) (pad false 2 []))⟩

theorem runway (k : ℕ) (l r : Bits) :
    iter (tick prog) ⟨N,l,pad false k (true::r)⟩ (k+1) = some ⟨B,pad true (k+1) l,r⟩ := by
  induction k generalizing l with
  | zero => rfl
  | succ k ih =>
    rw [pad_s false k]
    have a : iter (tick prog) ⟨N,l,false::pad false k (true::r)⟩ 1 =
        some ⟨N,true::l,pad false k (true::r)⟩ := rfl
    have b := followed a (ih (true::l))
    rw [pad_append, Nat.add_comm 1] at b
    exact b

theorem reach (n q : ℕ) (hp : q+2 ≤ n) :
    iter (tick prog) (start n q) (n-q-1) = some (point (n-q) q [] (pad false 2 [])) := by
  rw [show n-q-1=n-q-2+1 by omega]
  exact runway (n-q-2) _ _

theorem two (n : ℕ) (big : 5 ≤ n) : Outcome n [] [] (start n 2) :=
  (row n [] [] big).pull ⟨_,reach n 2 (by omega)⟩

def special (n : ℕ) : Zipper S :=
  ⟨N,false::false::false::block (n-2) [false],[false,false,false]⟩

theorem one (n : ℕ) (big : 5 ≤ n) :
    ((n-1).Prime ∧ ZeroStart.Path (tick prog) (start n 1) (special n)) ∨
    (¬ (n-1).Prime ∧ Outcome n [] [] (start n 1)) := by
  obtain ⟨a,s,hit,left,st⟩ := fullTrial core (n-1) (n-1-2) 0
    [false] (block 0 (pad false 2 [])) (by omega) (by omega)
  have path : ZeroStart.Path (tick prog) (start n 1)
      (flag s a [false] (block 0 (pad false 2 []))) :=
    (ZeroStart.Path.trans ⟨_,reach n 1 (by omega)⟩ st)
  cases a with
  | zero =>
    rw [show s=n-2 by omega] at path
    exact Or.inl ⟨hit.prime.mpr rfl,path.trans ⟨2,rfl⟩⟩
  | succ a =>
    have back := leftBack s a (n-4) 0 [] (pad false 2 []) (by omega)
    rw [show n-4+2=n-2 by omega] at back
    exact Or.inr ⟨mt hit.prime.mp (by omega),(row n [] [] big).pull (path.trans back)⟩
end TM101.Row
#print axioms TM101.Row.one
#print axioms TM101.Row.two
