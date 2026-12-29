import CrossOD
/-! A finite certificate per state, sign and distance up to 25.
Each certificate ends in a proved infinite ray or an actual cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
namespace TM17.Next.Cross

def startTape (s : Fin 17) (neg : Bool) (r : ℕ) : Tape 17 :=
  if neg then L s (zero r [true]) [] else R s [] (zero r [true])

def atTime (a : Tape 17) (t : ℕ) := (iterate machine a t).getD (vacant 0)

def safe (a : Tape 17) : Bool :=
  decide (a.s≠3 ∧ (a.s≠12 ∨ a.right[1]?.getD false=false ∨ a.right[2]?.getD false=false))

def certificate (a : Tape 17) : Bool :=
  decide (a.here=false ∧ a.s≠3 ∧ a.s≠12 ∧
    ((a.left=[] ∧ ∃ b : Bool, act machine a.s false=some (b,false,a.s)) ∨
     (a.right=[] ∧ ∃ b : Bool, act machine a.s false=some (b,true,a.s)))) ||
  decide (iterate machine a 6=some a ∧
    ∀ i : Fin 6, iterate machine a i.val=some (atTime a i.val) ∧ safe (atTime a i.val)=true)

def lag (s : Fin 17) (neg : Bool) (r : ℕ) : ℕ :=
  if r≤2 then (if r=0 ∧ s=10 then 26 else 10) else
  if neg then (if s=6 ∨ s=7 then 2*r+4 else 5)
  else if s=5 ∨ s=10 ∨ s=13 then 2*r+4 else r+5

def passes (s : Fin 17) (neg : Bool) (r : ℕ) : Bool :=
  let a := startTape s neg r
  let t := lag s neg r
  decide (iterate machine a t=some (atTime a t)) && certificate (atTime a t)

theorem done : ∀ (s : Fin 17) (neg : Bool) (r : Fin 26),
    (neg=true → s≠3 ∧ s≠14) → passes s neg r.val=true := by
  decide +kernel
end TM17.Next.Cross
#print axioms TM17.Next.Cross.done
