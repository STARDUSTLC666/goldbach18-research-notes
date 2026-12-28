import LongPath
import LongTape
import Target17
/-! The exact finite obligation imposed on this table by the time clause. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Long.Checked

theorem haltUnique {k : ℕ} {M : Machine k} {x : Config k} {i j : ℕ}
    (f : Rows.HaltAt M x i) (g : Rows.HaltAt M x j) : i=j := by
  suffices ∀ a b, Rows.HaltAt M x a → Rows.HaltAt M x b → b≤a by
    exact Nat.le_antisymm (this _ _ g f) (this _ _ f g)
  rintro a b ⟨u,p,stop⟩ ⟨_,q,_⟩
  by_contra! bigger
  rw [show b=a+(1+(b-a-1)) by omega,run_add,p] at q
  change run M u (1+(b-a-1))=some _ at q
  rw [run_add] at q
  change (step M u).bind _=some _ at q
  rw [stop] at q
  contradiction

theorem exactHalt (t : ℕ) : Rows.HaltAt table (blank 0) t ↔ t=18641697 := by
  have known : Rows.HaltAt table (blank 0) 18641697 :=
    ⟨_,halt18641697⟩
  exact ⟨fun h => haltUnique h known, fun e => e.symm ▸ known⟩

theorem finiteObligation : Rows.BlankSpec table 0 ↔
    ∃ n : ℕ, Rows.Bad n ∧ n ≤ 37283398 := by
  have a := (exactHalt 18641697).mpr rfl
  constructor
  · intro h
    exact h.2 18641697 a
  rintro ⟨n,b,le⟩
  refine ⟨iff_of_true ⟨_,a⟩ ⟨n,b⟩,?_⟩
  intro t h
  rw [(exactHalt t).mp h]
  exact ⟨n,b,le⟩

theorem refuteFromInterval
    (good : ∀ n : ℕ, 4≤n → n≤37283398 → n%2=0 → Rows.Has n) :
    ¬Rows.BlankSpec table 0 := by
  intro h
  obtain ⟨n,b,le⟩ := finiteObligation.mp h
  obtain ⟨lo,e,bad⟩ := (Rows.badIff n).mp b
  exact bad (good n lo le e)

theorem offer89 : run table (blank 0) 13116124 = some (pair 89 9) := by
  have g := iterate_sound path13116124
  rw [startView] at g
  exact g.trans (congrArg some (viewPair (by decide : 1≤89) 9 allZero_nil
    (allZero_zero 14 allZero_nil)))

theorem wrongTail : run table (blank 0) 13523399 = some (carry 88 9) := by
  have g := iterate_sound failure89
  rw [startView] at g
  exact g.trans (congrArg some (viewCarry (by decide : 1≤88) 9 allZero_nil
    (allZero_zero 14 allZero_nil)))

theorem rightNine : Go table 13523196 start (gate 9 2 (firstWord 89 []) (zero 14 [])) := by
  have g := (rightTest (p:=89) (q:=9) (by decide) (by decide) [] (zero 14 [])).2
  rw [z9] at g
  have t : exitTime 89 9 = 407072 := by unfold exitTime; rw [t89,t9]
  rw [t] at g
  exact appendStep path13116124 g _ rfl

end TM17.Long.Checked
#print axioms TM17.Long.Checked.exactHalt
#print axioms TM17.Long.Checked.finiteObligation
#print axioms TM17.Long.Checked.refuteFromInterval
#print axioms TM17.Long.Checked.offer89
#print axioms TM17.Long.Checked.wrongTail
#print axioms TM17.Long.Checked.rightNine
