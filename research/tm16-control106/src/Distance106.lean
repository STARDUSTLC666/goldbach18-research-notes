import Gap106
set_option autoImplicit false
set_option maxHeartbeats 300000000
set_option maxRecDepth 40000
namespace R106.Gap
theorem checked : tree [] 5=true := by decide +kernel

theorem apart (k x y : S) (a : k≠0) (f : Map16) (u : Function.Injective f) :
    4≤dist f k x y := sound u (by simp [Good]) a 5 checked

def renameAN (s : S) : S := if s=0 then 13 else if s=13 then 0 else s
theorem renamed : Function.Injective renameAN := by
  have e : ∀ s, renameAN (renameAN s)=s := by decide +kernel
  intro i j same
  rw [←e i,←e j,same]

theorem attain : ∀ k, k≠0 → dist renameAN k 2 2=4 := by decide +kernel
theorem extra : dist renameAN 0 2 2=3 := by decide +kernel

theorem sharp (k : S) (a : k≠0) :
    (∀ x y f, Function.Injective f → 4≤dist f k x y) ∧
    ∃ f, Function.Injective f ∧ dist f k 2 2=4 :=
  ⟨fun x y => apart k x y a,renameAN,renamed,attain _ a⟩
end R106.Gap
#print axioms R106.Gap.sharp
