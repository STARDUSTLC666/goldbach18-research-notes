import OrbitDrift
import OrbitHints
/-! Code 0 refutes a branch. A first return with enough ones gives 1.
Code 2 is inconclusive. Larger codes request an action at a missing slot.
An unknown action can be left undefined only when it will not be used. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck

def check (p : Plan) (n : ℕ) : ℕ → Cell → Cell → ℕ → ℕ → ℕ
  | 0,_,_,_,_ => 2
  | f+1,x,y,a,k =>
    if pos x=2 then if suff n x.right then 1 else 0 else
    if x=y ∧ k≠0 then 0 else
    match p x.s x.here with
    | none => 3+pos x
    | some u =>
      if a=0 then check p n f (moveTape x u) x k (2*k+1)
      else check p n f (moveTape x u) y (a-1) k

def probe (p : Plan) (n : ℕ) (x : Cell) :=
  check p n 800 x (vacant 0) 0 0

def firstProbe (p : Plan) :=
  match hint p with
  | some (i,d,k) => if escape p d k i left9 then 0 else 2
  | none => probe p 5 left9

def ask (p : Plan) :=
  let i := firstProbe p
  if i=1 then probe p 7 right9 else i

def closed : ℕ → Plan → Bool
  | 0,p => ask p == 0
  | d+1,p =>
    let i := ask p
    if i=0 then true else if i<3 then false else
    answers.all fun u => closed d (fill p (i-3) u)

end TM17.OrbitCheck
