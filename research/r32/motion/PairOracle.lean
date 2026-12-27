import PairStamp
/-! Arithmetic recognition of checkpoints. No simulation or equality
test on arbitrary functions from integer coordinates to bits is used. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace New18.Checkpoint
open Tick
variable {p q t n : ℕ}

def splitBit (n : ℕ) : Bool :=
  (List.range (n+1)).any fun p => decide (p.Prime ∧ (n-p).Prime)

theorem splitBit_ok (n : ℕ) : splitBit n = true ↔ Represents n := by
  simp only [splitBit,List.any_eq_true,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨p,h,a,b⟩
    exact ⟨p,n-p,a,b,by omega⟩
  rintro ⟨p,q,a,b,e⟩
  exact ⟨p,by omega,a,by rwa [show n-p=q by omega]⟩

def eligible (p q : ℕ) : Bool :=
  decide (1≤p ∧ 2≤q ∧ (p+q)%2=0) &&
    ((List.range (p+q)).all fun n => !decide (n%2=0 ∧ 4≤n) || splitBit n) &&
    ((List.range (p+q+1)).all fun a => !decide (a.Prime ∧ (p+q-a).Prime) || decide (a≤p))

theorem eligible_ok (p q : ℕ) : eligible p q = true ↔ Valid p q := by
  simp only [eligible,Bool.and_eq_true,List.all_eq_true,List.mem_range,
    Bool.or_eq_true,Bool.not_eq_true',decide_eq_false_iff_not,decide_eq_true_eq,splitBit_ok]
  constructor
  · rintro ⟨⟨⟨l,u,v⟩,f⟩,g⟩
    refine ⟨l,u,v,fun n b e h => (f n b).resolve_left (not_not.mpr ⟨e,h⟩),?_⟩
    intro a b x y s
    exact (g a (by omega)).resolve_left (not_not.mpr ⟨x,by rwa [show p+q-a=b by omega]⟩)
  rintro ⟨l,u,v,f,g⟩
  refine ⟨⟨⟨l,u,v⟩,?_⟩,?_⟩
  · intro n b
    exact or_iff_not_imp_left.mpr (fun h => f n b (not_not.mp h).1 (not_not.mp h).2)
  intro a b
  exact or_iff_not_imp_left.mpr (fun h => g a _ (not_not.mp h).1 (not_not.mp h).2 (by omega))

def arrival (p q : ℕ) : Option ℕ := if eligible p q then some (stamp p q) else none

theorem arrival_ok (t p q : ℕ) :
    arrival p q = some t ↔ run fullStep fullBlank t = fullPair p q := by
  rw [visit_iff,←eligible_ok,arrival]
  by_cases h : eligible p q = true
  · simp [h,eq_comm]
  simp [h]

theorem arrival_none (p q : ℕ) :
    arrival p q = none ↔ ∀ t, run fullStep fullBlank t ≠ fullPair p q := by
  simp only [Ne,←arrival_ok]
  cases arrival p q <;> simp

def maxSum (t : ℕ) := 2*(3*t/2).sqrt.sqrt+4

theorem sum_le (h : run fullStep fullBlank t = fullPair p q) : p+q≤maxSum t := by
  obtain ⟨v,rfl⟩ := (visit_iff t p q).mp h
  have e := index_eq v
  have l := v.2.1
  have f := lower_schedule (k:=rank p q) (fun n z => v.2.2.2.1 n (by omega))
  have u := (on_time v).2
  rw [schedule,width] at u
  obtain ⟨i,_,a⟩ := descent_time v (q-2) 2 (by decide) (by omega)
  rw [show p+(q-2)=2*rank p q+2 by omega] at a
  have low : 2*(rank p q)^4 ≤ 3*stamp p q := by omega
  have root : rank p q ≤ (3*stamp p q/2).sqrt.sqrt := by
    rw [Nat.le_sqrt',Nat.le_sqrt',←pow_mul,show (2:ℕ)*2=4 by rfl]
    omega
  unfold maxSum
  omega

def checkpoints (t : ℕ) : List (ℕ × ℕ) :=
  (List.range (maxSum t+1)).flatMap fun p =>
    ((List.range (maxSum t-p+1)).filter (fun q => decide (arrival p q = some t))).map
      fun q => (p,q)

theorem checkpoints_ok (t p q : ℕ) :
    (p,q) ∈ checkpoints t ↔ run fullStep fullBlank t = fullPair p q := by
  simp only [checkpoints,List.mem_flatMap,List.mem_range,List.mem_map,List.mem_filter,
    decide_eq_true_eq,Prod.mk.injEq,arrival_ok]
  constructor
  · rintro ⟨a,_,b,⟨_,x⟩,rfl,rfl⟩
    exact x
  intro h
  have := sum_le h
  exact ⟨p,by omega,q,⟨by omega,h⟩,rfl,rfl⟩

theorem singleton (a b : ℕ) (x : (p,q) ∈ checkpoints t) (y : (a,b) ∈ checkpoints t) :
    p=a ∧ q=b := by
  rw [checkpoints_ok,full_pair_iff] at x y
  exact injective (x.symm.trans y)
end New18.Checkpoint
#print axioms New18.Checkpoint.eligible_ok
#print axioms New18.Checkpoint.arrival_ok
#print axioms New18.Checkpoint.arrival_none
#print axioms New18.Checkpoint.sum_le
#print axioms New18.Checkpoint.checkpoints_ok
#print axioms New18.Checkpoint.singleton
