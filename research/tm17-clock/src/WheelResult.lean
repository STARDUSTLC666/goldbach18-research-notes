import WheelCount
/-! Exhaustive halting classification for the whole Recover17 family. -/
set_option autoImplicit false
set_option maxRecDepth 50000
set_option maxHeartbeats 5000000
namespace TM17.Recover.Stride
open Rows (HaltAt BlankSpec Bad)
def slots : List Slot := none :: actions.map some
def choices : List (Slot × Fin 17) := slots.product (List.finRange 17)

theorem exhaustive : choices.Nodup ∧ choices.length=1173 ∧ ∀ x, x∈choices := by
  have full : ∀ w d : Bool, ∀ j : Fin 17, (w,d,j)∈actions := by decide +kernel
  refine ⟨List.Nodup.product (by decide +kernel : slots.Nodup) (List.nodup_finRange 17),
    by decide +kernel, ?_⟩
  rintro ⟨q,s⟩
  apply List.mem_product.mpr
  refine ⟨?_,List.mem_finRange s⟩
  rcases q with _|⟨w,d,j⟩
  · exact List.mem_cons.mpr (.inl rfl)
  exact List.mem_cons.mpr (.inr (List.mem_map.mpr ⟨_,full w d j,rfl⟩))

def time (x : Slot × Fin 17) := predict x.1 x.2
def Finishes (x : Slot × Fin 17) : Prop := ∃ t, HaltAt (table x.1) (blank x.2) t

theorem census :
    choices.countP (fun x => (time x).isSome)=53 ∧
    choices.countP (fun x => (time x).isNone)=1120 ∧
    choices.countP (fun x => time x == some 1509)=1 ∧
    choices.all (fun x => decide ((time x).getD 0 ≤ 1509))=true := by decide +kernel

theorem classified (x : Slot × Fin 17) :
    ((time x).isSome=true ↔ Finishes x) ∧
    ((time x).isNone=true ↔ ¬Finishes x) := by
  have a : (time x).isSome=true ↔ Finishes x := by
    rw [Option.isSome_iff_exists]
    exact exists_congr fun t => (correct x.1 x.2 t).symm
  refine ⟨a,?_⟩
  rw [←a]
  cases time x <;> simp

theorem maxTime {q : Slot} {s : Fin 17} {t : ℕ} (stop : HaltAt (table q) (blank s) t) :
    t≤1509 := by
  have z := List.all_eq_true.mp census.2.2.2 (q,s) (exhaustive.2.2 _)
  have le : (predict q s).getD 0≤1509 := of_decide_eq_true z
  rwa [(correct q s t).mp stop] at le

theorem attained : HaltAt (table (some (false,true,6))) (blank 10) 1509 :=
  (correct _ _ _).mpr (by decide +kernel)

theorem family :
    (∃ q s, BlankSpec (table q) s) ↔ ¬∃ n, Bad n := by
  constructor
  · rintro ⟨q,s,h⟩ ex
    obtain ⟨t,f⟩ := h.1.mpr ex
    have := maxTime f
    have := Fold.noEarlyHalt h f
    omega
  intro no
  have safe (t : ℕ) : ¬HaltAt (table none) (blank 6) t := by
    rw [correct none 6 t,show predict none 6=none by decide +kernel]
    intro eq; cases eq
  exact ⟨none,6,iff_of_false (fun ⟨t,g⟩ => safe t g) no,fun t g => (safe t g).elim⟩

theorem wholeResult :
    choices.Nodup ∧ choices.length=1173 ∧ (∀ x, x∈choices) ∧
    choices.countP (fun x => (time x).isSome)=53 ∧
    choices.countP (fun x => (time x).isNone)=1120 ∧
    choices.countP (fun x => time x == some 1509)=1 ∧
    (∀ x, ((time x).isSome=true ↔ Finishes x) ∧ ((time x).isNone=true ↔ ¬Finishes x)) ∧
    (∀ q s t, HaltAt (table q) (blank s) t ↔ predict q s=some t) ∧
    (∀ q s t, HaltAt (table q) (blank s) t → t≤1509) ∧
    HaltAt (table (some (false,true,6))) (blank 10) 1509 ∧
    ((∃ q s, BlankSpec (Label.number (table q) s) 0) ↔ ¬∃ n, Bad n) := by
  refine ⟨exhaustive.1,exhaustive.2.1,exhaustive.2.2,census.1,census.2.1,census.2.2.1,
    classified,fun q s => correct q s,fun _ _ _ => maxTime,attained,?_⟩
  simp only [Label.numbered]
  exact family

end TM17.Recover.Stride
#print axioms TM17.Recover.Stride.wholeResult
#print axioms TM17.Recover.Stride.family
