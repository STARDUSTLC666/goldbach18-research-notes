from core import *
data=sum(s<<(i*5) for i,s in enumerate(slots))
first=sum(slots.index(j)<<(11*j)for j in range(32))
successors=sum((0 if a=='---'else 1+ord(a[2])-65)<<(5*i)for i,a in enumerate(tab().values()))
wr=sum((a[0]=='1')<<j for j,a in enumerate(tab().values()))
s=f"""import Mathlib.Tactic.IntervalCases
/-! The observed word consists only of the 1434 control states.
The low bit in each five-bit digit names the outgoing edge. It is
recoverable from the next state or the final missing instruction. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace R106
def packed : ℕ := {data}
def edge (i : ℕ) := (packed >>> (5*i))%32
def state (i : ℕ) := edge i / 2
def first (j : ℕ) := ({first} >>> (11*j))%2048
def target (j : ℕ) := ({successors} >>> (5*j))%32
def right : ℕ := {ref}
def left : ℕ := {allmask^ref}
def common : ℕ := {bulk}
def full : ℕ := {allmask}
def ink : ℕ := {wr}
def bit (m j : ℕ) := m.testBit j
def sign (b : Bool) : ℤ := if b then 1 else -1

theorem small (i : ℕ) : edge i < 32 := Nat.mod_lt _ (by decide)
theorem stateLt (i : ℕ) : state i < 16 := by unfold state; have := small i; omega
theorem every : ∀ j : Fin 32, first j.val≤1433 ∧ edge (first j.val)=j.val := by decide +kernel
theorem separate : ∀ j : Fin 16, target (2*j.val) ≠ target (2*j.val+1) := by decide +kernel
theorem places : ∀ i : Fin 1433, target (edge i.val)=state (i.val+1)+1 ∧ edge i.val≠26 := by
  decide +kernel
theorem endID : edge 1433=26 ∧ target 26=0 ∧ state 0=0 := by decide +kernel

structure Log where
  pos : ℕ → ℤ
  tape : ℕ → ℤ → Bool
  dir : ℕ → Bool
  color : ℕ → Bool
  put : ℕ → Bool
  origin : pos 0=0
  step : ∀ i, i<1433 → pos (i+1)=pos i + sign (dir (edge i))
  update : ∀ i, i<1433 → ∀ x, tape (i+1) x=if x=pos i then put (edge i) else tape i x
  seen : ∀ i, i≤1433 → tape i (pos i)=(color (state i) ^^ (edge i%2==1))

def Agrees (u : Log) (m v : ℕ) : Prop := ∀ j, j<32 → bit m j=true → u.dir j=bit v j
def Modes (u : Log) := Agrees u full right ∨ Agrees u full left ∨ Agrees u common common ∨ Agrees u common 0

end R106
"""
(dest/'Schedule106.lean').write_bytes(s.encode())
