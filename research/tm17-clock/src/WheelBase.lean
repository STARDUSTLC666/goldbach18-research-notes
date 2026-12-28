import RecoverStop
/-! The common Q0 configuration. The far left tail may be arbitrary. -/
set_option autoImplicit false
namespace TM17.Recover.Wheel
def wheel (n : ℕ) (l : Bits) : Tape 17 := ⟨16,true::false::one n (false::l),false,[]⟩
end TM17.Recover.Wheel
