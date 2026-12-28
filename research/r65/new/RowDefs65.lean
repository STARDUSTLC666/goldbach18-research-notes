import Result64
/-! Each row names one R64 quadruple. Its low 73 bits describe the
allowed choices at R0. A zero row is present even if no choice survives. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 3500
namespace Goldbach18.Rows65
open Masks61 Cross49 Four62 Graph63 Count64 Cuts64 Finset

abbrev Rows := List (Quad × ℕ)

def keys (R : Rows) := R.map Prod.fst

def Guards (s : Start) (R : Rows) : Prop :=
  ∀ {w : Word} {z : Fin 18}, w ∈ space (plan s true true) → Valid (machine w) 14 z →
    ∀ u ∈ R, Join63.proj w=u.1 → u.2.testBit (w 34).val=true

def tally (R : Rows) := (R.map fun u => bits (List.finRange 73) u.2).sum

def inside (s : Start) (q : Quad) : Bool :=
  hit (nets s .g) (Count64.pool s .g) q || hit (nets s .k) (Count64.pool s .k) q

/-- A structurally recursive merge reduces in the kernel. Appending
the rest at zero fuel preserves the permutation for every fuel value. -/
def weave : ℕ → List Quad → List Quad → List Quad
  | 0,K,L => K ++ L
  | _+1,[],L => L
  | _+1,x::xs,[] => x::xs
  | j+1,x::xs,y::ys =>
    if before x y then x :: weave j xs (y::ys) else y :: weave j (x::xs) ys

theorem weave_perm (j : ℕ) (K L : List Quad) : (weave j K L).Perm (K ++ L) := by
  induction j generalizing K L with
  | zero => exact List.Perm.refl _
  | succ j ih =>
    cases K with
    | nil => exact List.Perm.refl _
    | cons x xs =>
      cases L with
      | nil => simp [weave]
      | cons y ys =>
        rw [weave]
        split
        · exact (ih xs (y::ys)).cons x
        exact ((ih (x::xs) ys).cons y).trans List.perm_middle.symm

def joinList (K L : List Quad) := weave (K.length+L.length) K L

def RowCheck (s : Start) (R : Rows) (n m : ℕ) : Prop :=
  R.length=n ∧ tally R=m ∧ (keys R).IsChain before ∧ (keys R).all (inside s)=true ∧
  (joinList (keys R) (drops s .g)).IsChain before ∧
  (joinList (keys R) (drops s .k)).IsChain before

instance (s : Start) (R : Rows) (n m : ℕ) : Decidable (RowCheck s R n m) := by
  unfold RowCheck
  infer_instance

def full (s : Start) (R : Rows) := Join63.accepted s (keys R).toFinset
def both (A B : Rows) := full .fast A ∪ full .mid B

theorem distinct {K : List Quad} (h : K.IsChain before) : K.Nodup :=
  h.pairwise.imp fun {_u _v} p e => Nat.ne_of_lt p (congrArg rankQuad e)

theorem separated {K L : List Quad} (h : (joinList K L).IsChain before) : K.Disjoint L :=
  ((weave_perm _ K L).nodup (distinct h)).disjoint

variable {s : Start} {R : Rows} {n m : ℕ}

theorem RowCheck.fresh (h : RowCheck s R n m) : (keys R).Nodup :=
  distinct h.2.2.1

theorem RowCheck.fullSize (h : RowCheck s R n m) : (full s R).card=weight s * n := by
  rw [full,Join63.exactSlice,List.toFinset_card_of_nodup h.fresh,keys,List.length_map,h.1]

end Goldbach18.Rows65
#print axioms Goldbach18.Rows65.weave_perm
#print axioms Goldbach18.Rows65.distinct
#print axioms Goldbach18.Rows65.separated
#print axioms Goldbach18.Rows65.RowCheck.fresh
#print axioms Goldbach18.Rows65.RowCheck.fullSize
