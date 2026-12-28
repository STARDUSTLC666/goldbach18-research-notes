import Fold68
/-! A finite partition refinement rules out *every* exact quotient of
R57 on fewer than eighteen states, regardless of how classes are chosen. -/
set_option autoImplicit false
set_option maxHeartbeats 4500000
set_option maxRecDepth 12000
namespace Goldbach18.Fold68
open Port56
variable {j k : ℕ} {M : Machine j} {N : Machine k} {e : Fin j → Fin k}

def similar (M : Machine j) : ℕ → Fin j → Fin j → Bool
  | 0,_,_ => true
  | n+1,s,t => [false,true].all fun b =>
    match act M s b, act M t b with
    | none,none => true
    | some (w,d,u),some (v,a,r) => decide (w=v ∧ d=a) && similar M n u r
    | _,_ => false

theorem similar_of_equal (h : exactMap M N e) (n : ℕ) (s t : Fin j) (q : e s=e t) :
    similar M n s t=true := by
  induction n generalizing s t with
  | zero => rfl
  | succ n ih =>
    rw [similar]
    apply List.all_eq_true.mpr
    intro b _
    have x := (h s b).symm.trans ((congrArg (fun y => act N y b) q).trans (h t b))
    cases hs : act M s b with
    | none =>
      cases ht : act M t b <;> simp [hs,ht] at x ⊢
    | some c =>
      obtain ⟨w,d,u⟩ := c
      cases ht : act M t b with
      | none => simp [hs,ht] at x
      | some z =>
        obtain ⟨v,a,r⟩ := z
        obtain ⟨rfl,rfl,q⟩ : w=v ∧ d=a ∧ e u=e r := by
          simpa only [hs,ht,Option.map_some,fixMove,Option.some.injEq,Prod.mk.injEq] using x
        exact Bool.and_eq_true_iff.mpr ⟨by simp,ih u r q⟩

theorem bound (h : exactMap M N e) (n : ℕ)
    (t : ∀ a b, similar M n a b=true → a=b) : j≤k := by
  have g : Function.Injective e := fun a b q => t a b (similar_of_equal h n a b q)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective e g

theorem limit57 {e : Fin 18 → Fin k} (h : exactMap Wheel57.tm N e) : 18≤k :=
  bound h 3 (by decide +kernel)

theorem limit14 {e : Fin 14 → Fin k} (h : exactMap (tm 14) N e) : 14≤k :=
  bound h 2 (by decide +kernel)

/-- Representatives of fourteen pairwise distinguishable states of
the original R56 parity table. -/
def repState (i : Fin 14) : Fin 18 := ⟨if i.val<10 then i.val else i.val+4,by split <;> omega⟩

theorem minimumParity {e : Fin 18 → Fin k} (h : exactMap (engine false) N e) : 14≤k := by
  have sep : ∀ i j, similar (engine false) 2 (repState i) (repState j)=true → i=j :=
    by decide +kernel
  have g : Function.Injective (e ∘ repState) :=
    fun a b q => sep a b (similar_of_equal h 2 _ _ q)
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ g

theorem sharpParity : IsLeast {n : ℕ | ∃ (M : Machine n) (e : Fin 18 → Fin n),
    exactMap (engine false) M e} 14 :=
  ⟨⟨tm 14,fold 14,(matchesTable 14 (.inl rfl)).1⟩,fun _ ⟨_,_,h⟩ => minimumParity h⟩

end Goldbach18.Fold68
#print axioms Goldbach18.Fold68.similar_of_equal
#print axioms Goldbach18.Fold68.bound
#print axioms Goldbach18.Fold68.limit57
#print axioms Goldbach18.Fold68.limit14
#print axioms Goldbach18.Fold68.minimumParity
#print axioms Goldbach18.Fold68.sharpParity
