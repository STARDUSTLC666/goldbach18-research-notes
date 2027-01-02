import SwitchSearch
/-! A two-marker launch for arbitrary rows. -/
set_option autoImplicit false
namespace TM104.Switch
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


end TM104.Switch
#print axioms TM104.Switch.two
