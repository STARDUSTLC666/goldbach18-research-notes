import Delta64
/-! Check a sorted list of eliminated quadruples without materializing
the often much larger set of all quadruples passing the pair screens. -/
set_option autoImplicit false
set_option maxHeartbeats 500000
set_option maxRecDepth 4000
namespace Goldbach18.Count64
open Masks61 Cross49 Four62 Graph63 Finset

abbrev Tripdrop := Start → Branch → List Quad
abbrev Lengths := Start → Branch → ℕ

def NoHit (s : Start) (L : List Quad) : Prop :=
  ∀ {w : Word} {z : Fin 18}, w ∈ space (plan s true true) → Valid (machine w) 14 z →
    (w 12,w 20,w 22,w 24) ∉ L

def rankQuad (u : Quad) : ℕ :=
  ((u.1.val * 73 + u.2.1.val) * 73 + u.2.2.1.val) * 73 + u.2.2.2.val

def before (u v : Quad) := rankQuad u < rankQuad v

instance (u v : Quad) : Decidable (before u v) := by
  unfold before
  infer_instance

instance : Trans before before before := ⟨fun a b => Nat.lt_trans a b⟩

def hit (A : Net) (d : Allow) (u : Quad) : Bool :=
  decide (u.1 ∈ d.g ∧ u.2.1 ∈ d.k ∧ u.2.2.1 ∈ d.l ∧ u.2.2.2 ∈ d.m ∧
    Good A u.1 u.2.1 u.2.2.1 u.2.2.2)

def DropCheck (s : Start) (b : Branch) (A : Net) (L : List Quad) (n : ℕ) : Prop :=
  L.length=n ∧ L.IsChain before ∧ L.all (hit A (Count64.pool s b))=true

instance (s : Start) (b : Branch) (A : Net) (L : List Quad) (n : ℕ) :
    Decidable (DropCheck s b A L n) := by
  unfold DropCheck
  infer_instance

def CheckedDrops (F : Family) (D : Tripdrop) (N : Lengths) : Prop :=
  ∀ s b, b≠.all → DropCheck s b (F s b) (D s b) (N s b)

def SafeDrops (D : Tripdrop) : Prop := ∀ s b, b≠.all → NoHit s (D s b)

variable {s : Start} {b : Branch} {A : Net} {L : List Quad} {n : ℕ}

theorem DropCheck.distinct (h : DropCheck s b A L n) : L.Nodup := by
  exact h.2.1.pairwise.imp fun {u v} p e => Nat.ne_of_lt p (congrArg rankQuad e)

theorem DropCheck.count (h : DropCheck s b A L n) : L.toFinset.card=n :=
  (List.toFinset_card_of_nodup h.distinct).trans h.1

theorem DropCheck.inside (h : DropCheck s b A L n) : L.toFinset ⊆ part s b A := by
  intro u t
  obtain ⟨g,k,l,m⟩ := u
  have q := List.all_eq_true.mp h.2.2 _ (List.mem_toFinset.mp t)
  exact List.mem_toFinset.mpr (contains A _ _ _ _ (of_decide_eq_true q))

theorem DropCheck.accepted (h : DropCheck s b A L n) :
    Join63.accepted s L.toFinset ⊆ Join63.accepted s (part s b A) := by
  intro w hw
  obtain ⟨q,p⟩ := mem_filter.mp hw
  exact mem_filter.mpr ⟨q,h.inside p⟩

theorem NoHit.absent (h : NoHit s L) {w : Word} {z : Fin 18} (v : Valid (machine w) 14 z) :
    w ∉ Join63.accepted s L.toFinset := by
  intro hw
  obtain ⟨q,p⟩ := mem_filter.mp hw
  exact h q v (List.mem_toFinset.mp p)

end Goldbach18.Count64
#print axioms Goldbach18.Count64.DropCheck.distinct
#print axioms Goldbach18.Count64.DropCheck.count
#print axioms Goldbach18.Count64.DropCheck.inside
#print axioms Goldbach18.Count64.DropCheck.accepted
#print axioms Goldbach18.Count64.NoHit.absent
