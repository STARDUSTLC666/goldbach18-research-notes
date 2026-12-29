import BeaconAddress
import Mathlib.Data.Fintype.Fin
/-! Classification on the pure four-periodic background.
Unlike the genuine inputs of BeaconSwitch there is no finite header. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 24000
namespace TM17.Beacon.Bare

def pat (a : Fin 4) (i : ℤ) := decide (2≤(i+a.val)%4)
def input (a : Fin 4) (s : Fin 17) : Config 17 := (s,pat a)
def clip (g : ℕ → Bool) : ℕ → Bits
  | 0 => []
  | n+1 => g 0 :: clip (fun i => g (i+1)) n

def approx (a : Fin 4) (s : Fin 17) (n : ℕ) : Tape 17 :=
  ⟨s,clip (fun j => pat a (.negSucc j)) n,pat a 0,clip (fun j => pat a (.ofNat (j+1))) n⟩

def times (a : Fin 4) : List ℕ :=
  match a with
  | 0 => [2236,36,49,8,8,38,32,2018,2026,2028,8,1932,1976,36,2,2,2026]
  | 1 => [2015,35,1925,7,7,1977,283,1923,1935,2029,2235,2025,33,35,3,3,1935]
  | 2 => [1904,34,0,2234,6,286,28,1924,1846,2238,2014,1934,0,294,4,30,1954]
  | _ => [1845,0,0,2027,3,2013,1975,1925,2237,2027,37,1933,37,2013,5,1,2233]

def stopTime (a : Fin 4) (s : Fin 17) : ℕ := (times a)[s.val]?.getD 0
def exc (a : Fin 4) (s : Fin 17) := (a==2 && s==12) || (a==3 && s==1)
def ready (y : Tape 17) :=
  y.s==1 && y.here &&
    y.left.take 11 == [false,false,false,false,false,false,false,true,false,true,true] &&
    y.right.take 6 == [false,false,false,false,true,true]

def test (a : Fin 4) (s : Fin 17) : Bool :=
  let t := stopTime a s
  exc a s || (decide (t≤2238) &&
    match iterate machine (approx a s (t+1)) (if t<1597 then t else t-1597) with
    | none => false
    | some y => if t<1597 then (finiteStep machine y).isNone else ready y)

theorem facts : ∀ a s, test a s=true := by decide +kernel

def count (f : Fin 4 → Fin 17 → Bool) :=
  ((List.finRange 4).flatMap fun a => (List.finRange 17).filter (f a)).length
theorem totals : count exc=2 ∧ count (fun a s => !exc a s && decide (1597≤stopTime a s))=34 ∧
    count (fun a s => !exc a s && decide (stopTime a s<1597))=32 := by decide +kernel

end TM17.Beacon.Bare
#print axioms TM17.Beacon.Bare.facts
#print axioms TM17.Beacon.Bare.totals
