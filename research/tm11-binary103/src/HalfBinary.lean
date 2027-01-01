import HalfForce
/-! Recursing on the left half yields a terminating binary converter.
The right half carries one bit and quotient-sized padding. -/
set_option autoImplicit false
set_option maxHeartbeats 1300000
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port

abbrev U := Fin 11
def mark : Labels U := ⟨1,0,9,3,4,5,6,7,8,9,10⟩
def tint : Code := ⟨true,false,false,true,false,true⟩

/-- Roles in order B A D F G H I K L M N. The extra state D inspects
the second cell in the right copy when the input to halve is even. -/
def binary : Rules U
  | 0,false => some (false,false,9)
  | 0,true => some (true,true,0)
  | 1,false => some (false,true,7)
  | 1,true => some (true,true,1)
  | 2,false => none
  | 2,true => some (true,false,0)
  | 3,false => some (true,true,3)
  | 3,true => some (true,false,9)
  | 4,false => some (false,false,5)
  | 4,true => some (false,false,4)
  | 5,false => some (true,false,6)
  | 5,true => some (true,false,5)
  | 6,false => some (false,true,1)
  | 6,true => some (false,true,8)
  | 7,false => some (false,true,10)
  | 7,true => some (false,true,2)
  | 8,false => some (false,true,3)
  | 8,true => some (true,true,8)
  | 9,false => some (false,false,0)
  | 9,true => some (true,false,4)
  | _,false => some (true,true,10)
  | _,true => some (true,true,0)

theorem retained : Bare binary mark tint := by constructor <;> rfl

/-- The data value n is encoded by n+1 ones on the left.
The head is on the separator. The right tail is an arbitrary history. -/
def input (n : ℕ) (l r : Bits) : Zipper U :=
  ⟨0,pad true (n+1) l,false::r⟩
def out (l r : Bits) : Zipper U := ⟨2,false::false::true::l,false::r⟩
def frame (bit : Bool) (quot : ℕ) (r : Bits) := bit::pad true quot (false::r)

theorem entry (n : ℕ) (l r : Bits) :
    input n (false::false::false::l) r = probe mark tint (n+2) l r := by
  unfold probe trial
  rw [Nat.add_sub_cancel]
  rfl

theorem done (l r : Bits) :
    Go binary 8 (input 0 (false::false::false::l) r) (out (false::l) r) := by rfl

theorem oddBit (j : ℕ) (l r : Bits) :
    Go binary (Oclock (j+1)+2) (input (2*j+1) (false::false::false::l) r)
      (input j (false::false::l) (frame true j r)) := by
  rw [entry,show 2*j+1+2=2*(j+1)+1 by omega]
  apply (oddTime retained (j+1) (by omega) l r).chain
  unfold oddEnd input frame trail
  change Go binary 2 ⟨9,pad true (j+1) (false::false::l),false::pad true (j+1) (false::r)⟩ _
  rw [pad_s true j,pad_s true j (false::r)]
  rfl

theorem evenBit (j : ℕ) (pos : 1 ≤ j) (l r : Bits) :
    Go binary (Eclock (j+1)+5) (input (2*j) (false::false::false::l) r)
      (input j (false::l) (frame false j r)) := by
  rw [entry,show 2*j+2=2*(j+1) by omega]
  apply (evenTime retained (j+1) (by omega) l r).chain
  unfold evenEnd atK ZeroStart.guard trail input frame
  rw [Nat.add_sub_cancel]
  change Go binary 5 ⟨7,false::pad true (j+1) (false::l),true::pad true j (false::r)⟩ _
  obtain ⟨k,rfl⟩ := Nat.exists_eq_add_of_le pos
  rw [Nat.add_comm 1 k]
  rw [pad_s true (k+1),pad_s true k (false::r)]
  rfl

end TM103.Half
#print axioms TM103.Half.done
#print axioms TM103.Half.oddBit
#print axioms TM103.Half.evenBit
