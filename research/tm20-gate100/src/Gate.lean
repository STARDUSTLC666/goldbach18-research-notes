import TmGoldbach17BlankSearch
/-! A conditional bound for keeping the R99 core unchanged away from
Q1. The gate specification prescribes two right moves followed by a
hole or by three left moves restoring the tape and the M entry. -/
set_option autoImplicit false
set_option maxRecDepth 30000
set_option maxHeartbeats 8000000
namespace TM19.Gate
open ZeroStart
inductive S where
  | D | A | B | E | F | G | H | I | J | K | L | M | N | O | P | Q | X | Y | Z
  deriving DecidableEq
open S
abbrev Slot := Option (Instr S)

def table (a b : Bool) (r : S) (x z u : Slot) : Rules S
  | D, false => (some (false,true,O))
  | D, true => (some (true,false,P))
  | A, false => (some (false,true,K))
  | A, true => (some (true,true,A))
  | B, false => (some (false,false,M))
  | B, true => (some (true,true,B))
  | E, false => (some (false,false,J))
  | E, true => (some (false,true,P))
  | F, false => (some (true,true,F))
  | F, true => (some (true,false,M))
  | G, false => (some (false,false,H))
  | G, true => (some (false,false,G))
  | H, false => (some (true,false,I))
  | H, true => (some (true,false,H))
  | I, false => (some (false,true,A))
  | I, true => (some (false,true,L))
  | J, false => (some (false,true,J))
  | J, true => (some (false,true,P))
  | K, false => (some (false,true,N))
  | K, true => (some (false,true,D))
  | L, false => (some (false,true,F))
  | L, true => (some (true,true,L))
  | M, false => (some (false,true,O))
  | M, true => (some (true,false,G))
  | N, false => (some (true,true,N))
  | N, true => (some (true,true,B))
  | O, false => (some (true,false,P))
  | O, true => (some (true,true,B))
  | P, false => (some (true,false,Q))
  | P, true => (some (true,true,P))
  | Q, false => (some (false,false,E))
  | Q, true => some (a,true,X)
  | X, false => x
  | X, true => some (b,true,Y)
  | Y, false => none
  | Y, true => some (true,false,r)
  | Z, false => z
  | Z, true => u

def short (a b : Bool) (r s : S) (x z u : Slot) :=
  table a b r x z u r b = some (true,false,s) ∧
  table a b r x z u s a = some (false,false,M)

theorem localGate {a b : Bool} {r s : S} {x z u : Slot} (h : short a b r s x z u)
    (l t : Bits) :
    let f := tick (table a b r x z u)
    Stops f ⟨Q,l,true::true::false::t⟩ 2 ∧
    iter f ⟨Q,l,true::true::true::t⟩ 5 = some (Lpos M l (false::true::true::t)) := by
  dsimp only
  refine ⟨⟨⟨Y,b::a::l,false::t⟩,rfl,rfl⟩,?_⟩
  let g := table a b r x z u
  have e : iter (tick g) ⟨Q,l,true::true::true::t⟩ 3=some ⟨r,a::l,b::true::t⟩ := rfl
  have m : iter (tick g) ⟨r,a::l,b::true::t⟩ 1=some ⟨s,l,a::true::true::t⟩ := by
    change (table a b r x z u r b).map _=_
    rw [h.1]
    rfl
  have f : iter (tick g) ⟨s,l,a::true::true::t⟩ 1=some (Lpos M l (false::true::true::t)) := by
    change (table a b r x z u s a).map _=_
    rw [h.2]
    rfl
  exact followed (followed e m) f

theorem narrow {a b : Bool} {r s : S} {x z u : Slot} (h : short a b r s x z u) :
    (s=B ∨ s=X ∨ s=Z) ∧ (r=X ∨ r=Z) := by
  obtain ⟨p,q⟩ := h
  have hs : s=B ∨ s=X ∨ s=Z := by
    cases s <;> cases a <;> simp [table] at q ⊢
  refine ⟨hs,?_⟩
  rcases hs with rfl|rfl|rfl <;> cases r <;> cases b <;> simp [table] at p ⊢

/-- A late visit to M and a late stop are both impossible. -/
def Bound (g : Rules S) (q : S) :=
  ∀ n, 159 < n → ∀ w, iter (tick g) (seed q) n=some w →
    w.state ≠ M ∧ tick g w ≠ none

theorem brief {g : Rules S} {q : S} (k : ℕ) (small : k ≤ 159)
    (h : iter (tick g) (seed q) (k+1) = none) : Bound g q := by
  intro t long z a
  obtain ⟨v,e⟩ : ∃ v,t=k+1+v := ⟨t-(k+1),by omega⟩
  rw [e,iter_add,h] at a
  contradiction

def protect (g : Rules S) (w : Zipper S) := if w.state=M then none else tick g w

theorem forever {g : Rules S} {q : S} (k d : ℕ) (l : Bits → Zipper S)
    (t b : Bits) (p : 0 < d) (lo : k≤159) (a : iter (tick g) (seed q) k=some (l t))
    (u : ∀ v, iter (protect g) (l v) d = some (l (b++v))) : Bound g q := by
  intro n long w reach
  have no (i : ℕ) (v : Bits) : ¬ Stops (protect g) (l v) i := by
    induction i using Nat.strongRecOn generalizing v with
    | ind i ih =>
      intro s
      obtain ⟨le,r⟩ := stop_split (u v) s
      exact ih _ (by omega) _ r
  have good (i : ℕ) (x : Zipper S) (path : iter (protect g) (l t) i=some x) :
      x.state ≠ M ∧ tick g x ≠ none := by
    have miss : protect g x ≠ none := fun h => no i t ⟨x,path,h⟩
    unfold protect at miss
    split at miss
    · contradiction
    · exact ⟨by assumption,miss⟩
  have sim (i : ℕ) : iter (protect g) (l t) i=iter (tick g) (l t) i := by
    induction i with
    | zero => rfl
    | succ i ih =>
      change (iter (protect g) (l t) i).bind (protect g)=(iter (tick g) (l t) i).bind (tick g)
      rw [←ih]
      cases e : iter (protect g) (l t) i with
      | none => rfl
      | some x => simp [protect,(good i x e).1]
  obtain ⟨v,rfl⟩ : ∃ v, n=k+v := ⟨n-k,by omega⟩
  rw [iter_add,a,Option.bind_some,←sim] at reach
  exact good v w reach

theorem right {g : Rules S} {q : S} (k d : ℕ) (s : S) (l r t b : Bits) (lo : k≤159)
    (a : iter (tick g) (seed q) k=some ⟨s,l++t,r⟩)
    (u : ∀ v, iter (protect g) ⟨s,l++v,r⟩ (d+1)=some ⟨s,l++(b++v),r⟩) : Bound g q :=
  forever k (d+1) (fun v => ⟨s,l++v,r⟩) t b (by omega) lo a u

theorem left {g : Rules S} {q : S} (k d : ℕ) (s : S) (l r t b : Bits) (lo : k≤159)
    (a : iter (tick g) (seed q) k=some ⟨s,l,r++t⟩)
    (u : ∀ v, iter (protect g) ⟨s,l,r++v⟩ (d+1)=some ⟨s,l,r++(b++v)⟩) : Bound g q :=
  forever k (d+1) (fun v => ⟨s,l,r++v⟩) t b (by omega) lo a u

def g0 (z u : Slot) := table false false X (some (true,false,B)) z u
def g1 (u : Slot) := table false false X (some (true,false,Z)) (some (false,false,M)) u
def g2 (x u : Slot) := table false false Z x (some (true,false,B)) u
def g3 (u : Slot) := table false false Z (some (false,false,M)) (some (true,false,X)) u
def g4 (x z : Slot) := table false true Z x z (some (true,false,B))
def g5 (z : Slot) := table false true Z (some (false,false,M)) z (some (true,false,X))
def g6 (x : Slot) := table false true Z x (some (false,false,M)) (some (true,false,Z))
def g7 (z : Slot) := table true false X (some (true,false,Z)) z (some (false,false,M))
def g8 (x : Slot) := table true false Z x (some (true,false,Z)) (some (false,false,M))
end TM19.Gate
#print axioms TM19.Gate.narrow
#print axioms TM19.Gate.localGate
