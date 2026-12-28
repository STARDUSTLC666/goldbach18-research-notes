import Volume61
import IgniteWheel60
/-! Intersect a disjoint list of certificate families with a search
space that prescribes an arbitrary subset of the 36 entries. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16000
namespace Goldbach18.Masks61
open Finset Patch60

abbrev Plan := Slot → Option Digit
def options (t : Plan) (i : Slot) : Finset Digit :=
  match t i with
  | none => univ
  | some x => {x}
def space (t : Plan) : Finset Word := Fintype.piFinset (options t)
def factor (t : Plan) (p : Pattern) (i : Slot) : ℕ :=
  match t i with
  | none => ways p i
  | some x => if i.val=0 ∨ mask p i ≠ 0 then (if mask p i=x then 1 else 0) else 1

def amount (t : Plan) (p : Pattern) := (List.ofFn (factor t p)).prod

lemma overlap (t : Plan) (p : Pattern) (i : Slot) :
    (pick p i ∩ options t i).card=factor t p i := by
  unfold pick options factor ways
  cases t i with
  | none => split <;> simp [Digit]
  | some x =>
    by_cases u : i.val=0 ∨ mask p i ≠ 0
    · rw [ite_eq_left u,ite_eq_left u]
      by_cases v : mask p i=x <;> simp [v]
      simp_all
      tauto
    rw [ite_eq_right u,ite_eq_right u]
    simp_all

theorem partSize (t : Plan) (p : Pattern) : (family p ∩ space t).card=amount t p := by
  have eq : family p ∩ space t=Fintype.piFinset (fun i => pick p i ∩ options t i) := by
    ext w
    simp [family,space,Fintype.mem_piFinset,forall_and]
  rw [eq,Fintype.card_piFinset,amount,List.prod_ofFn]
  exact prod_congr rfl fun i _ => overlap t p i

theorem totalIn (t : Plan) (L : List Pattern) (h : L.Pairwise Apart) :
    (group L ∩ space t).card=(L.map (amount t)).sum := by
  induction L with
  | nil => simp [group]
  | cons p L ih =>
    obtain ⟨a,b⟩ := List.pairwise_cons.mp h
    have u : Disjoint (family p ∩ space t) (group L ∩ space t) := by
      apply disjoint_left.mpr
      intro w h₁ h₂
      obtain ⟨q,g,e⟩ := mem_biUnion.mp (mem_inter.mp h₂).1
      exact disjoint_left.mp (separate (a q (List.mem_toFinset.mp g))) (mem_inter.mp h₁).1 e
    have j : group (p::L) = family p ∪ group L := by
      rw [group,List.toFinset_cons,biUnion_insert,group]
    rw [j,union_inter_distrib_right,card_union_of_disjoint u,partSize,ih b,List.map_cons,List.sum_cons]

def digit (B : Machine 18) (i : Slot) : Digit :=
  ⟨encode (act B ⟨i.val/2,by omega⟩ (decide (i.val%2=1))) % 73,by omega⟩

inductive Start where
  | one | fast | mid
  deriving DecidableEq

def template : Start → Machine 18
  | .one => OneRepair60.tm
  | .fast => Ignite60.tm (true,none)
  | .mid => Ignite60.tm (false,none)

def plan (s : Start) (g l : Bool) : Plan := fun i =>
  if (s ≠ .one ∧ i.val=34) ∨ (g=true ∧ (i.val=12 ∨ i.val=20)) ∨
     (l=true ∧ (i.val=22 ∨ i.val=24)) then none
  else some (digit (template s) i)

theorem coincide (s : Start) :
    space (plan s true false) ∩ space (plan s false true) = space (plan s false false) := by
  have slot (i : Slot) : options (plan s true false) i ∩ options (plan s false true) i =
      options (plan s false false) i := by
    unfold options plan
    simp only [Bool.false_eq_true,false_and,or_false,true_and,false_or]
    split_ifs <;> simp_all
    omega
  ext w
  simp only [mem_inter,space,Fintype.mem_piFinset,← forall_and]
  simp only [← mem_inter,slot]

end Goldbach18.Masks61
#print axioms Goldbach18.Masks61.totalIn
#print axioms Goldbach18.Masks61.coincide
