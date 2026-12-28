import Logic67
/-! An executable checker for finite graphs recognizing half-tapes.
The ordered edges supply a finite list of obligations. Each obligation
comes with a successor index, avoiding a search over all live nodes. -/
set_option autoImplicit false
set_option maxHeartbeats 900000
namespace Goldbach18.Check67
open Cross49 Patch60 Masks61 Change62

abbrev Edge := Bool × ℕ
abbrev Graph := ℕ → List Edge
abbrev Node := Fin 18 × ℕ × ℕ × List (List ℕ)

structure Cert where
  cube : RMask64.Cube
  p : ℕ
  q : ℕ
  edges : List (List Edge)
  nodes : List Node

def graph (c : Cert) : Graph := fun i => c.edges[i]?.getD []
def table (s : Start) (c : Cert) := machine (partialWord (RMask64.fix s c.cube))

def has (E : Graph) (i : ℕ) (b : Bool) (j : ℕ) : Bool :=
  (E i).any (fun e => decide (e.1=b ∧ e.2=j))

def path (E : Graph) : ℕ → Bits → Bool
  | i, [] => has E i false i
  | i, b::r => (E i).any (fun e => decide (e.1=b) && path E e.2 r)

def beginOK (E : Graph) (p q : ℕ) : List Node → Bool
  | [] => false
  | (s,i,j,_)::_ => decide (s=14) && path E i [] &&
    path E j (one (p+1) (false::one (q+1) []))

def align {α β : Type} (f : α → β → Bool) : List α → List β → Bool
  | [], [] => true
  | a::l, b::r => f a b && align f l r
  | _, _ => false

def rightOK (E : Graph) (N : List Node) (u : Fin 18) (w : Bool)
    (i t : ℕ) (k : ℕ) : Bool :=
  match N[k]? with
  | none => false
  | some (v,l,r,_) => decide (v=u ∧ r=t) && has E l w i

def leftOK (E : Graph) (N : List Node) (u : Fin 18) (w : Bool)
    (t : ℕ) (a : Edge) (k : ℕ) : Bool :=
  match N[k]? with
  | none => false
  | some (v,l,r,_) => decide (v=u ∧ l=a.2) &&
    (E r).any (fun e => decide (e.1=a.1) && has E e.2 w t)

def relay (A : Machine 18) (E : Graph) (N : List Node) (s : Fin 18)
    (i : ℕ) (b : Edge) (xs : List ℕ) : Bool :=
  match act A s b.1 with
  | none => false
  | some (w,true,u) =>
    match xs with
    | [k] => rightOK E N u w i b.2 k
    | _ => false
  | some (w,false,u) => align (leftOK E N u w b.2) (E i) xs

def rowOK (A : Machine 18) (E : Graph) (N : List Node) (x : Node) : Bool :=
  align (relay A E N x.1 x.2.1) (E x.2.2.1) x.2.2.2

local instance (p q : ℕ) : Decidable (Terminates p q) := by unfold Terminates; infer_instance

def verify (s : Start) (d : Cert) : Bool :=
  decide (1≤d.p ∧ 2≤d.q ∧ Terminates d.p d.q) &&
  beginOK (graph d) d.p d.q d.nodes &&
  d.nodes.all (rowOK (table s d) (graph d) d.nodes)

end Goldbach18.Check67
