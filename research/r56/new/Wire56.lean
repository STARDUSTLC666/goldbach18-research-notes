import Variants56
/-! A duplicate-free parametrization of all seven routed rows. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Wire56
open Port56 Port56Tail

abbrev I := Fin 7
abbrev Z := Fin 3
abbrev Raw := (I → I) × (I → Z)

def off (a : Z) : Option (Move 18) :=
  if a=0 then some (false,true,14) else some (false,false,if a=1 then 2 else 15)
def plug (x : Raw) : Plug := fun i =>
  (off (x.2 (Kit.index i)),some (true,true,names (x.1 (Kit.index i))))
abbrev table (x : Raw) := board (plug x)

theorem entry (x : Raw) (i : I) :
    table x (names i)=(off (x.2 i),some (true,true,names (x.1 i))) := by
  fin_cases i <;> rfl

theorem routed (x : Raw) : Routed (plug x) := by
  refine ⟨fun i => ⟨x.1 i,congrArg Prod.snd (entry x i)⟩,?_⟩
  intro i
  have h : act (table x) (names i) false=off (x.2 i) := congrArg Prod.fst (entry x i)
  change act (table x) (names i) false=_ ∨ act (table x) (names i) false=_ ∨
    act (table x) (names i) false=_
  rw [h]
  generalize x.2 i=a
  fin_cases a <;> decide +kernel

theorem inject : Function.Injective table := by
  intro x y h
  have t (i : I) := (entry x i).symm.trans ((congrFun h (names i)).trans (entry y i))
  have a : ∀ i j : I, names i=names j → i=j := by decide +kernel
  have b : ∀ i j : Z, off i=off j → i=j := by decide +kernel
  apply Prod.ext <;> funext i
  · exact a _ _ (congrArg (fun z => z.2.2) (Option.some.inj (Prod.mk.inj (t i)).2))
  exact b _ _ (Prod.mk.inj (t i)).1

theorem fill {f : Plug} (h : Routed f) : ∃ x : Raw, table x=board f := by
  choose n u using h.1
  have zero (i : I) : ∃ j : Z, act (board f) (names i) false=off j := by
    rcases h.2 i with a|a|a
    · exact ⟨0,a⟩
    · exact ⟨1,a⟩
    exact ⟨2,a⟩
  choose z b using zero
  refine ⟨(n,z),?_⟩
  have g (i : I) : table (n,z) (names i)=board f (names i) :=
    (entry _ _).trans (Prod.ext (b i).symm (u i).symm)
  funext i
  fin_cases i <;> first | rfl | exact g 0 | exact g 1 | exact g 2 | exact g 3 | exact g 4 | exact g 5 | exact g 6

theorem number : Nat.card Raw=1801088541 := by
  simp [Raw,I,Z,Nat.card_eq_fintype_card]

end Goldbach18.Wire56
#print axioms Goldbach18.Wire56.inject
#print axioms Goldbach18.Wire56.fill
#print axioms Goldbach18.Wire56.number
