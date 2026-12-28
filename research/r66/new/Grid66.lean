import Use66
import Result65
import Weave66
import CounterRule66
/-! Exhaust the Single template by covering all admissible (L0,M0) pairs
at each (G0,K0). Six points use separate infinite computations. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 20000
namespace Goldbach18.Sets66
open Cross49 Masks61 RMask64 Graph63 Four62 Count64

def live (A : Net) (ls : List Digit) (g k : Digit) := bitsOf ls fun l =>
  if (A.gl g).testBit l.val && (A.kl k).testBit l.val
  then push l (A.gm g &&& A.km k &&& A.lm l) else 0

def tail6 : List RMask64.Row := [(45,27,5,45),(48,25,47,41),
  (52,25,17,51),(52,25,37,51),(52,25,53,51),(52,45,25,51)]

def escape (g k : Digit) := bitsOf tail6 fun x =>
  if x.1=g ∧ x.2.1=k then band (some x.2.2.1) (some x.2.2.2) else 0

def fullCheck (A : Net) (B : Allow) (D : Batch) :=
  B.g.all fun g =>
    let md := keepG D g
    B.k.all fun k =>
      (!(A.gk g).testBit k.val) || (let y := live A B.l g k
                                    (y &&& (marksK md k ||| escape g k)) == y)

end Goldbach18.Sets66
