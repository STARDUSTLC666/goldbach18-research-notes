import Cards62
/-! Fix L0 (or M0) to 0RF and inspect R0 while the other slot stays open. -/
set_option autoImplicit false
set_option maxHeartbeats 55000000
set_option maxRecDepth 40000
namespace Goldbach18.Change62
open Cross49 Patch60 Masks61
variable {w : Word} {s : Start} {z : Fin 18}

def pin (left : Bool) (r : Digit) : Patch :=
  if left then (some 23,none,some r) else (none,some 23,some r)

def checks (s : Start) (left : Bool) (B : List (Digit × Cert)) :=
  B.all fun (r,c) => verify (fill s (pin left r)) c

theorem constrain {left : Bool} {B : List (Digit × Cert)}
    (good : checks s left B=true)
    (h : w ∈ space (plan s false true)) (v : Valid (machine w) 14 z)
    (eq : (if left then w 22 else w 24)=23) : w 34 ∈ optionsLeft B := by
  unfold checks at good
  apply fresh
  intro d g
  apply sound (P:=fill s (pin left (w 34))) (w:=w) _ d
    (List.all_eq_true.mp good (w 34,d) g) v
  cases left
  · change w 24=23 at eq
    apply extend h
    · exact .inl rfl
    · exact .inr (by rw [eq];rfl)
    · exact .inr rfl
  change w 22=23 at eq
  apply extend h
  · exact .inr (by rw [eq];rfl)
  · exact .inl rfl
  · exact .inr rfl

end Goldbach18.Change62
#print axioms Goldbach18.Change62.constrain
