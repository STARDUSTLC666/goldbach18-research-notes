import Online19
/-! Looking just past the separator instead of testing parity:
locally correct, but even an arbitrary marked branch cannot repair startup. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM19.Marker
open ZeroStart Online S
abbrev Action := Option (Instr S)
def probe (a : Action) : Rules S
  | Y,true => some (true,true,Y)
  | Y,false => some (false,true,Z)
  | Z,false => none
  | Z,true => a
  | s,b => prog s b

theorem scan (a : Action) (n : ℕ) (l r : Bits) :
    iter (tick (probe a)) ⟨Y,l,pad true n (false::r)⟩ (n+1) =
      some ⟨Z,false::pad true n l,r⟩ := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [pad_s, ←pad_append true n, show n+1+1=1+(n+1) by omega,iter_add]
    exact ih (true::l)

theorem detect (a : Action) (n : ℕ) (l r : Bits) :
    Stops (tick (probe a)) ⟨M,l,false::false::pad true n (false::false::r)⟩
      (2+(n+1)) := by
  exact ⟨_, by rw [iter_add]; exact scan a n (true::false::l) (false::r),rfl⟩

def restart : Action := some (true,false,B)
theorem marked (n : ℕ) (l r : Bits) :
    iter (tick (probe restart)) ⟨M,l,false::false::pad true (n+1) (false::true::r)⟩
      (2+(n+1+1)+2) =
    some ⟨M,pad true n (true::false::l),true::false::true::r⟩ := by
  rw [iter_add]
  have go := scan restart (n+1) (true::false::l) (true::r)
  have first : iter (tick (probe restart))
      ⟨M,l,false::false::pad true (n+1) (false::true::r)⟩ (2+(n+1+1)) =
      some ⟨Z,false::pad true (n+1) (true::false::l),true::r⟩ := by
    rw [iter_add];exact go
  rw [first,pad_s]
  rfl

theorem failsD (a : Action) : Stops (tick (probe a)) (seed D) 16 := by
  exact ⟨⟨Z,[false,true,true,false,false,false,false],[]⟩,rfl,rfl⟩
theorem failsO (a : Action) : Stops (tick (probe a)) (seed O) 15 := by
  exact ⟨⟨Z,[false,true,true,false,false,false,false],[]⟩,rfl,rfl⟩
end TM19.Marker
#print axioms TM19.Marker.detect
#print axioms TM19.Marker.marked
#print axioms TM19.Marker.failsD
#print axioms TM19.Marker.failsO
