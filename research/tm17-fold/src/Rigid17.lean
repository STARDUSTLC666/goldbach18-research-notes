import LearnProof
import FoldResult
/-! The only 17-state models for this finite prefix are renamings of the
total table, even when no controller states are shown to the observer. -/
set_option autoImplicit false
namespace TM17.Fold.Data

theorem unique {M : Machine 17} {s : Fin 17} (h : Records M s) :
    ∃ u : Fin 17 → Fin 17, Function.Bijective u ∧ u 0=s ∧ ∀ a b, Slot M u a b := by
  obtain ⟨f,e,p⟩ := recover h
  obtain ⟨ini,g⟩ := determine p
  have inj := independent p
  exact ⟨_,⟨inj,Finite.surjective_of_injective inj⟩,ini.symm.trans e,g⟩

theorem totalOfRecords {M : Machine 17} {s : Fin 17} (h : Records M s)
    (a : Fin 17) (b : Bool) : (act M a b).isSome=true := by
  obtain ⟨u,bij,_,all⟩ := unique h
  obtain ⟨i,rfl⟩ := bij.2 a
  rw [all i b,Option.isSome_map]
  exact total i b

theorem needMore {k : ℕ} {M : Machine k} {s : Fin k}
    (h : Records M s) (hole : ∃ i b, act M i b=none) : 18≤k := by
  have := lower h
  by_contra! low
  obtain rfl : k=17 := by omega
  obtain ⟨i,b,e⟩ := hole
  have x := totalOfRecords h i b
  rw [e] at x
  contradiction

theorem noHalt {k : ℕ} {M : Machine k} {s : Fin k}
    (bound : k≤17) (h : Records M s) (t : ℕ) : ¬Rows.HaltAt M (blank s) t := by
  rintro ⟨x,_,a⟩
  have e : act M x.1 (x.2 0)=none := Option.map_eq_none_iff.mp a
  have := needMore h ⟨_,_,e⟩
  omega

theorem cannotCompile {M : Machine 17} {s : Fin 17} (h : Records M s)
    (convert : ∀ i, event i → ∃ t, Rows.HaltAt M (blank s) t) :
    ¬∃ n, Rows.Bad n := by
  intro miss
  obtain ⟨i,g⟩ := eventIff.mpr miss
  obtain ⟨t,a⟩ := convert i g
  exact noHalt le_rfl h t a

theorem rigidity :
    Records program 0 ∧
    (∀ {k : ℕ} {M : Machine k} {s : Fin k}, Records M s → 17≤k) ∧
    (∀ {k : ℕ} {M : Machine k} {s : Fin k}, Records M s →
      (∃ i b, act M i b=none) → 18≤k) ∧
    (∀ {M : Machine 17} {s : Fin 17}, Records M s →
      ∃ u : Fin 17 → Fin 17, Function.Bijective u ∧ u 0=s ∧ ∀ a b, Slot M u a b) :=
  ⟨exampleTrace,fun h => lower h,fun h => needMore h,fun h => unique h⟩

end TM17.Fold.Data
#print axioms TM17.Fold.Data.rigidity
#print axioms TM17.Fold.Data.noHalt
#print axioms TM17.Fold.Data.cannotCompile

