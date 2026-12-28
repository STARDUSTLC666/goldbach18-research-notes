import Filter56
import BootExclusive57
/-! Exact quotients of the parity filter. State 0 boots the machine.
The quotient need not be injective except over the observed entry. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
set_option maxRecDepth 10000
namespace Goldbach18.Fold68
open Port56

variable {j k : ℕ} {M : Machine j} {N : Machine k} {e : Fin j → Fin k}

def push (e : Fin j → Fin k) (x : Config j) : Config k := (e x.1,x.2)
def fixMove (e : Fin j → Fin k) (m : Move j) : Move k := (m.1,m.2.1,e m.2.2)
def exactMap (M : Machine j) (N : Machine k) (e : Fin j → Fin k) : Prop :=
  ∀ s b, act N (e s) b = (act M s b).map (fixMove e)
instance : Decidable (exactMap M N e) := by unfold exactMap; infer_instance

theorem step_map (h : exactMap M N e) (x : Config j) :
    step N (push e x)=(step M x).map (push e) := by
  unfold step
  change (act N (e x.1) (x.2 0)).map _=((act M x.1 (x.2 0)).map _).map _
  rw [h]
  cases act M x.1 (x.2 0) with
  | none => rfl
  | some a => obtain ⟨w,d,u⟩ := a; rfl

theorem run_map (h : exactMap M N e) (x : Config j) (n : ℕ) :
    run N (push e x) n=(run M x n).map (push e) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run N (push e x) n).bind _=((run M x n).bind _).map _
    rw [ih]
    cases run M x n with
    | none => rfl
    | some y => exact step_map h y

theorem reflect (h : exactMap M N e) (s : Fin j) (hs : ∀ t, e t=e s → t=s)
    (x : Config j) (p q : ℕ) :
    reaches N (push e x) (pair (e s) p q) ↔ reaches M x (pair s p q) := by
  constructor
  · rintro ⟨n,v,a⟩
    rw [run_map h] at a
    obtain ⟨⟨t,l⟩,r,f⟩ := Option.map_eq_some_iff.mp a
    have b := hs t (congrArg Prod.fst f)
    subst t
    have c := congrArg Prod.snd f
    exact ⟨n,v,r.trans (congrArg some (Prod.ext rfl c))⟩
  rintro ⟨n,v,a⟩
  exact ⟨n,v,by rw [run_map h,a]; rfl⟩

variable (k : ℕ) [NeZero k]

/-- Parity classes merge H,K,M,N and I,L respectively. -/
def fold (s : Fin 18) : Fin k :=
  match s.val with
  | 0 => 5 | 1 => 1 | 2 => 2 | 3 => 3 | 4 => 4 | 5 => 0
  | 6 => 6 | 7 => 7 | 8 => 8 | 9 => 9
  | 10 => 7 | 11 => 8 | 12 => 7 | 13 => 7
  | 14 => 10 | 15 => 11 | 16 => 12 | _ => 13

def tm : Machine k := fun s =>
  match s.val with
  | 0 => (some (true,false,12),some (false,true,10))
  | 1 => (some (false,false,5),some (true,true,6))
  | 2 => (some (false,false,11),some (true,false,2))
  | 3 => (some (false,false,0),some (false,true,12))
  | 4 => (some (true,false,1),some (false,false,9))
  | 5 => (some (true,true,11),some (true,false,0))
  | 6 => (some (false,true,10),some (true,true,7))
  | 7 => (some (false,true,10),some (true,true,8))
  | 8 => (some (false,false,2),some (true,true,7))
  | 9 => (some (true,false,11),some (true,false,9))
  | 10 => (some (false,true,3),some (true,true,13))
  | 11 => (some (false,true,10),some (true,false,2))
  | 12 => (some (true,false,4),some (true,true,12))
  | 13 => (none,some (true,true,1))
  | _ => (none,none)

theorem matchesTable (h : k=14 ∨ k=17) :
    exactMap (engine false) (tm k) (fold k) ∧
    (∀ t, fold k t=fold k 14 → t=14) ∧
    fold k 5=0 ∧ fold k 14=10 ∧ fold k 17=13 ∧
    (10 : Fin k) ≠ 13 ∧ (tm k 13).1=none := by
  rcases h with rfl|rfl
  · exact proved14
  exact proved17
where
  proved14 :
    exactMap (engine false) (tm 14) (fold 14) ∧
    (∀ t, fold 14 t=fold 14 14 → t=14) ∧
    fold 14 5=0 ∧ fold 14 14=10 ∧ fold 14 17=13 ∧
    (10 : Fin 14) ≠ 13 ∧ (tm 14 13).1=none := by decide +kernel
  proved17 :
    exactMap (engine false) (tm 17) (fold 17) ∧
    (∀ t, fold 17 t=fold 17 14 → t=14) ∧
    fold 17 5=0 ∧ fold 17 14=10 ∧ fold 17 17=13 ∧
    (10 : Fin 17) ≠ 13 ∧ (tm 17 13).1=none := by decide +kernel
end Goldbach18.Fold68
#print axioms Goldbach18.Fold68.step_map
#print axioms Goldbach18.Fold68.run_map
#print axioms Goldbach18.Fold68.reflect
#print axioms Goldbach18.Fold68.matchesTable
