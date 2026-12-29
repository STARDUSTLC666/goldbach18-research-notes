import SpoolBlank
/-! Renaming the initial state cannot repair this particular blank launch. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Spool

def outcome (s : Fin 17) : Option ℕ :=
  if s=3 ∨ s=16 then some 9 else if s=9 then some 0 else
  if s=14 then some 8 else if s=15 then some 1 else none

def Escapes (z : Tape 17) :=
  z.here=false ∧ ((z.left=[] ∧
    (act table z.s false=some (false,false,z.s) ∨ act table z.s false=some (true,false,z.s))) ∨
    (z.right=[] ∧ act table z.s false=some (false,true,z.s)))

def correct : Option ℕ → Option (Tape 17) → Prop
  | none, some z => Escapes z
  | some _, some z => finiteStep table z=none
  | _, none => False

instance (u : Option ℕ) (a : Option (Tape 17)) : Decidable (correct u a) := by
  cases u <;> cases a <;> simp only [correct,Escapes] <;> infer_instance

theorem finiteCheck :
    ∀ s : Fin 17, correct (outcome s) (iterate table (vacant s) ((outcome s).getD 4)) :=
  by decide +kernel

theorem waitLeft (s : Fin 17) (b : Bool)
    (a : act table s false=some (b,false,s)) (k : ℕ) (r : Bits) :
    Go table k (L s [] r) (L s [] (rep b k r)) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have v : Go table 1 (L s [] (rep b k r)) (L s [] (rep b (k+1) r)) := by
      change (act table s false).map (moveTape _)=_
      rw [a];rfl
    exact ih.plus v

theorem drift {z : Tape 17} (h : Escapes z) (k : ℕ) : ∃ y, Go table k z y := by
  rcases z with ⟨s,l,b,r⟩
  change b=false ∧ ((l=[] ∧
    (act table s false=some (false,false,s) ∨ act table s false=some (true,false,s))) ∨
    (r=[] ∧ act table s false=some (false,true,s))) at h
  rcases h with ⟨rfl,⟨rfl,a|a⟩|⟨rfl,a⟩⟩
  · exact ⟨_,waitLeft _ _ a k r⟩
  · exact ⟨_,waitLeft _ _ a k r⟩
  exact ⟨_,waitRight _ a k l⟩

theorem allStarts (s : Fin 17) (t : ℕ) :
    HaltAt (blank s) t ↔ outcome s=some t := by
  have h := finiteCheck s
  cases e : outcome s with
  | none =>
    rw [e] at h
    cases a : iterate table (vacant s) 4 with
    | none =>
      change correct none (iterate table (vacant s) 4) at h
      rw [a] at h
      exact False.elim h
    | some z =>
      change correct none (iterate table (vacant s) 4) at h
      rw [a] at h
      obtain ⟨y,g⟩ := drift (z:=z) h (t+1)
      have path := iterate_sound ((show Go table 4 (vacant s) z from a).plus g)
      rw [view_vacant] at path
      constructor
      · intro v
        rw [tooLate v (by omega)] at path
        contradiction
      intro eq
      contradiction
  | some k =>
    rw [e] at h
    change correct (some k) (iterate table (vacant s) k) at h
    cases a : iterate table (vacant s) k with
    | none =>
      rw [a] at h
      exact False.elim h
    | some z =>
      rw [a] at h
      have path := iterate_sound (show Go table k (vacant s) z from a)
      rw [view_vacant] at path
      have final : step table (view z)=none := by
        change finiteStep table z=none at h
        unfold finiteStep at h
        rw [Option.map_eq_none_iff] at h
        unfold step
        change ((if z.here then (table z.s).2 else (table z.s).1)).map _=none
        rw [h]
        rfl
      have exactTime : HaltAt (blank s) k := ⟨_,path,final⟩
      exact ⟨fun g => congrArg some (unique exactTime g), fun eq => Option.some.inj eq ▸ exactTime⟩

end TM17.Spool
#print axioms TM17.Spool.allStarts
