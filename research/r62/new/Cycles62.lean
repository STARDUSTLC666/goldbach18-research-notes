import Pump62
/-! All cycles below restart with an extra zero in an arbitrary tail.
The first two entries of the residual list use a different growth rule. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 16000
namespace Goldbach18.Change62
open Cross49 Seed54 Patch60 Masks61

def residual : List Triple := [(22, 23, 32), (22, 23, 46), (23, 23, 32), (23, 23, 46), (23, 23, 50), (23, 43, 32), (23, 43, 46), (23, 43, 50), (23, 45, 32), (23, 45, 46), (47, 23, 32), (47, 23, 46), (47, 23, 48), (47, 23, 50), (58, 23, 50)]

def direct (a b r : Option (Move 18)) : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (some (false,false,5),some (true,true,6))
  | 2 => (some (false,false,15),some (true,false,2))
  | 3 => (some (false,false,5),some (false,true,16))
  | 4 => (some (true,false,7),some (false,false,9))
  | 5 => (some (true,false,16),some (false,false,17))
  | 6 => (some (false,true,14),some (false,true,7))
  | 7 => (some (false,false,10),some (true,true,8))
  | 8 => (some (false,false,9),some (true,true,7))
  | 9 => (some (true,false,15),some (true,false,9))
  | 10 => (some (true,true,15),some (true,false,11))
  | 11 => (a,some (true,false,12))
  | 12 => (b,some (true,false,10))
  | 13 => (some (false,true,14),some (true,true,13))
  | 14 => (some (false,true,3),some (true,true,0))
  | 15 => (some (false,true,14),some (true,false,2))
  | 16 => (some (true,false,4),some (true,true,16))
  | _ => (r,some (false,true,9))

lemma equal0 : model (23, 23, 32)=direct (some (false,true,5)) (some (false,true,5)) (some (true,true,7)) := by
  apply funext
  decide +kernel

lemma equal1 : model (23, 23, 46)=direct (some (false,true,5)) (some (false,true,5)) (some (true,false,11)) := by
  apply funext
  decide +kernel

lemma equal2 : model (23, 23, 50)=direct (some (false,true,5)) (some (false,true,5)) (some (true,false,12)) := by
  apply funext
  decide +kernel

lemma equal3 : model (23, 43, 32)=direct (some (false,true,5)) (some (false,true,10)) (some (true,true,7)) := by
  apply funext
  decide +kernel

lemma equal4 : model (23, 43, 46)=direct (some (false,true,5)) (some (false,true,10)) (some (true,false,11)) := by
  apply funext
  decide +kernel

lemma equal5 : model (23, 43, 50)=direct (some (false,true,5)) (some (false,true,10)) (some (true,false,12)) := by
  apply funext
  decide +kernel

lemma equal6 : model (23, 45, 32)=direct (some (false,true,5)) (some (false,false,11)) (some (true,true,7)) := by
  apply funext
  decide +kernel

lemma equal7 : model (23, 45, 46)=direct (some (false,true,5)) (some (false,false,11)) (some (true,false,11)) := by
  apply funext
  decide +kernel

lemma equal8 : model (47, 23, 32)=direct (some (false,true,11)) (some (false,true,5)) (some (true,true,7)) := by
  apply funext
  decide +kernel

lemma equal9 : model (47, 23, 46)=direct (some (false,true,11)) (some (false,true,5)) (some (true,false,11)) := by
  apply funext
  decide +kernel

lemma equal10 : model (47, 23, 48)=direct (some (false,true,11)) (some (false,true,5)) (some (true,true,11)) := by
  apply funext
  decide +kernel

lemma equal11 : model (47, 23, 50)=direct (some (false,true,11)) (some (false,true,5)) (some (true,false,12)) := by
  apply funext
  decide +kernel

lemma equal12 : model (58, 23, 50)=direct (some (true,false,14)) (some (false,true,5)) (some (true,false,12)) := by
  apply funext
  decide +kernel

theorem alternatives : ∀ u ∈ residual, Pumps u ∨
    (u.1=22 ∧ u.2.1=23 ∧ (u.2.2=32 ∨ u.2.2=46)) := by
  intro u h
  simp only [residual,List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · right; decide +kernel
  · right; decide +kernel
  · left
    refine ⟨16,5,fun x => ⟨10,[],true,x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal0]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨15,3,fun x => ⟨11,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal1]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨15,3,fun x => ⟨12,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal2]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨18,5,fun x => ⟨10,[],true,x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal3]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨17,3,fun x => ⟨11,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal4]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨17,5,fun x => ⟨12,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal5]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨12,5,fun x => ⟨10,[],true,x⟩,
      [true, true, false, true, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal6]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨13,3,fun x => ⟨11,[],false,true::x⟩,
      [true, true, false, true, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal7]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨16,7,fun x => ⟨10,[],true,x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal8]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨15,5,fun x => ⟨11,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal9]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨33,1,fun x => ⟨11,x,false,[]⟩,
      [true, true, true, false, true, true, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal10]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨15,3,fun x => ⟨12,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal11]
      exact fun x => ⟨false::x,rfl⟩
  · left
    refine ⟨15,3,fun x => ⟨12,[],false,true::x⟩,
      [true, true, true, false, true, false, true, true, true],by decide,?_,?_⟩
    · decide +kernel
    · rw [equal12]
      exact fun x => ⟨false::x,rfl⟩

end Goldbach18.Change62
#print axioms Goldbach18.Change62.alternatives
