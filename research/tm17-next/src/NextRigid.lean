import NextTrace
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Prod
/-! Trace rigidity of the single-mark machine, with an arbitrary
fixed map on control states. No injectivity or totality is assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 8192
namespace TM17.Next.Touch
variable {k : ℕ} {m : Machine k} {f : Fin 17 → Fin k}

def ink (table : Machine k) (i : Fin k) (b : Bool) :=
  (act table i b).map (fun r => (r.1,r.2.1))

def nextInk (table : Machine k) (i : Fin k) (b c : Bool) :=
  (act table i b).bind (fun r => ink table r.2.2 c)

/-- Distinguishing the rows takes at most two transition lookups. -/
theorem separate : ∀ i j,
    (∀ b, ink machine0 i b=ink machine0 j b) →
    (∀ b c, nextInk machine0 i b c=nextInk machine0 j b c) → i=j := by
  decide +kernel

theorem sameInk (h : Follows m f) (i : Fin 17) (b : Bool) :
    ink m (f i) b=ink machine0 i b := by
  unfold ink
  rw [mustAgree h]
  cases act machine0 i b <;> rfl

theorem sameNext (h : Follows m f) (i : Fin 17) (b c : Bool) :
    nextInk m (f i) b c=nextInk machine0 i b c := by
  unfold nextInk
  rw [mustAgree h]
  cases act machine0 i b with
  | none => rfl
  | some t => exact sameInk h t.2.2 c

theorem injective (h : Follows m f) : Function.Injective f := by
  intro i j eq
  apply separate
  · intro b
    rw [←sameInk h,←sameInk h j,eq]
  intro b c
  rw [←sameNext h,←sameNext h j,eq]

theorem lower (h : Follows m f) : 17≤k := by
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective f (injective h)

theorem identical (h : Follows m f) (le : k≤17) :
    Function.Bijective f ∧
    (∀ j b, act m (f j) b=(act machine0 j b).map (mapped f)) ∧
    ∀ x, step m x≠none := by
  have g : Function.Bijective f := by
    have e : k=17 := le_antisymm le (lower h)
    subst k
    exact ⟨injective h,Finite.injective_iff_surjective.mp (injective h)⟩
  refine ⟨g,mustAgree h,?_⟩
  rintro ⟨s,v⟩ dead
  obtain ⟨i,rfl⟩ := g.2 s
  change (act m (f i) (v 0)).map (paint v)=none at dead
  rw [mustAgree h,Option.map_eq_none_iff,Option.map_eq_none_iff] at dead
  exact everyDefined i (v 0) dead

/-- A decoder of state and symbol must recover the source pair
at each nonterminal visit from some defined instruction.
No fixed state assignment is assumed in this alternative. -/
def Decodes (table : Machine k) (d : Fin k × Bool → Fin 17 × Bool) : Prop :=
  ∀ t x, run machine0 initial0 t=some x → ¬flag x →
    ∃ i b, act table i b≠none ∧ d (i,b)=(x.1,x.2 0)

theorem slots {d : Fin k × Bool → Fin 17 × Bool}
    (h : Decodes m d) (le : k≤17) : ∀ i b, act m i b≠none := by
  classical
  let Live := {a : Fin k × Bool // act m a.1 a.2≠none}
  have surj : Function.Surjective (fun a : Live => d a.val) := by
    rintro ⟨j,y⟩
    obtain ⟨t,x,p,e,r,q⟩ := ordinary j y
    obtain ⟨i,b,a,g⟩ := h t x p q
    exact ⟨⟨(i,b),a⟩,by simpa only [e,r] using g⟩
  have many := Fintype.card_le_of_surjective _ surj
  intro i b dead
  have few : Fintype.card Live < Fintype.card (Fin k × Bool) :=
    Fintype.card_subtype_lt (p:=fun a : Fin k × Bool => act m a.1 a.2≠none)
      (x:=(i,b)) (fun ok => ok dead)
  simp only [Fintype.card_prod,Fintype.card_fin,Fintype.card_bool] at many few
  omega

end TM17.Next.Touch
#print axioms TM17.Next.Touch.injective
#print axioms TM17.Next.Touch.identical
#print axioms TM17.Next.Touch.slots
