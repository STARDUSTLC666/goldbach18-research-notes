import DriftWindow59
/-! Small test sets work simultaneously for every wiring. They only
assume eventual progress and correctness on the displayed inputs. -/
set_option autoImplicit false
set_option maxHeartbeats 14000000
set_option maxRecDepth 25000
namespace Goldbach18.Drift59
open Powers58 Port56 Strip58 Finset
variable {g : Plug}

theorem affordable (g : Plug) : strides (board g) ∈ parts 10 10 := by
  apply listed _ (ten g)
  intro p hp
  have l := show p ≤ cost (strides (board g)) from
    single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) hp
  exact mem_Icc.mpr ⟨(belongs.mp hp).1.le,l.trans (ten g)⟩

def Covers (A B : List ℕ) : Prop :=
  ∀ S ∈ parts 10 10, ∃ q ∈ A, ∃ b ∈ B, q < b ∧ ∀ d ∈ S, d ∣ b-q

instance (A B : List ℕ) : Decidable (Covers A B) := by unfold Covers;infer_instance

theorem panel (pr : Progress g) (A B : List ℕ)
    (hp : ∀ q ∈ A, q.Prime) (hc : ∀ b ∈ B, ¬b.Prime) (cv : Covers A B)
    (ok : ∀ q ∈ A ++ B, RightAtTwo g q) : ∃ q ∈ A, Marked g q := by
  obtain ⟨q,u,b,v,lt,dvd⟩ := cv _ (affordable g)
  refine ⟨q,u,marked (D:=b-q) pr (hp q u) dvd ?_ (ok q (List.mem_append.mpr (.inl u))) ?_⟩
  · rw [Nat.add_sub_of_le lt.le]
    exact hc b v
  rw [Nat.add_sub_of_le lt.le]
  exact ok b (List.mem_append.mpr (.inr v))

theorem six_cover : Covers [13,17,19] [33,34,49] := by decide +kernel

theorem six (pr : Progress g) (ok : ∀ q ∈ [13,17,19,33,34,49], RightAtTwo g q) :
    Marked g 13 ∨ Marked g 17 ∨ Marked g 19 := by
  obtain ⟨q,h,t⟩ := panel pr _ _ (by decide +kernel) (by decide +kernel) six_cover ok
  simp only [List.mem_cons,List.not_mem_nil,or_false] at h
  rcases h with rfl|rfl|rfl
  · exact .inl t
  · exact .inr (.inl t)
  exact .inr (.inr t)

theorem fixed19 (pr : Progress g)
    (ok : ∀ q ∈ [19,27,33,39,40,49,55], RightAtTwo g q) : Marked g 19 := by
  obtain ⟨q,h,t⟩ := panel pr [19] [27,33,39,40,49,55]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok
  rwa [List.mem_singleton.mp h] at t

theorem fixed47 (pr : Progress g)
    (ok : ∀ q ∈ [47,56,68,75,77,87,95], RightAtTwo g q) : Marked g 47 := by
  obtain ⟨q,h,t⟩ := panel pr [47] [56,68,75,77,87,95]
    (by decide +kernel) (by decide +kernel) (by decide +kernel) ok
  rwa [List.mem_singleton.mp h] at t

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.panel
#print axioms Goldbach18.Drift59.six
#print axioms Goldbach18.Drift59.fixed19
#print axioms Goldbach18.Drift59.fixed47
