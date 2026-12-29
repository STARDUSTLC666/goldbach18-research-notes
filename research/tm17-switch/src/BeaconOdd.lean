import BeaconBare
/-! All 34 long transients hit the *odd* row 11. The halt here
cannot serve as evidence for a missing even sum. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Beacon.Bare
open Switch
variable {t u : ℕ}

theorem odd (l r : Bits) : HaltAt (view (lane 11 l r)) 1597 := by
  have a := leftComposite (by decide : 3≤8) (by decide) 3 l r
  have b := rightComposite (by decide : 3≤7) (by decide) (by decide : 2≤4) (by decide) l r
  have c := leftComposite (by decide : 3≤6) (by decide) 5 l r
  have d := rightComposite (by decide : 3≤5) (by decide) (by decide : 2≤6) (by decide) l r
  have e := leftComposite (by decide : 3≤4) (by decide) 7 l r
  have f := rightComposite (by decide : 3≤3) (by decide) (by decide : 2≤8) (by decide) l r
  have g := edge (by decide : 2≤9) (by decide) l r
  have p := (((((a.plus b).plus c).plus d).plus e).plus f).plus g
  exact ⟨_,iterate_sound (p.time (by decide +kernel : _ = 1597)),rfl⟩

theorem readReady {y : Tape 17} (h : ready y=true) : HaltAt (view y) 1597 := by
  simp only [ready,Bool.and_eq_true,beq_iff_eq] at h
  obtain ⟨⟨⟨a,b⟩,c⟩,d⟩ := h
  have eq : y = lane 11 (y.left.drop 11) (y.right.drop 6) := by
    obtain ⟨s,left,here,right⟩ := y
    dsimp at a b c d
    subst s here
    have z := List.take_append_drop 11 left
    have w := List.take_append_drop 6 right
    rw [c] at z
    rw [d] at w
    exact congrArg₂ (fun x z => (⟨1,x,true,z⟩ : Tape 17)) z.symm w.symm
  rw [eq]
  exact odd _ _

theorem join {x : Tape 17} (h :
    (match iterate machine x (if t<1597 then t else t-1597) with
    | none => false
    | some y => if t<1597 then (finiteStep machine y).isNone else ready y)=true) :
    HaltAt (view x) t := by
  by_cases small : t<1597
  · rw [ite_eq_left small] at h
    cases e : iterate machine x t with
    | none => rw [e] at h;contradiction
    | some y =>
      simp only [e,small,ite_true,Option.isNone_iff_eq_none] at h
      refine ⟨_,iterate_sound e,?_⟩
      have a : act machine y.s y.here = none := Option.map_eq_none_iff.mp h
      rw [stepView]
      change (act machine y.s y.here).map _=_
      rw [a];rfl
  rw [ite_eq_right small] at h
  cases e : iterate machine x (t-1597) with
  | none => rw [e] at h;contradiction
  | some y =>
    simp only [e,small,ite_false] at h
    have g := liftHalt e (readReady h)
    rwa [Nat.sub_add_cancel (by omega : 1597≤t)] at g

theorem clipValue (g : ℕ → Bool) {n j : ℕ} (h : j<n) :
    (clip g n)[j]?.getD false=g j := by
  induction n generalizing g j with
  | zero => omega
  | succ n ih =>
    cases j with
    | zero => rfl
    | succ j => exact ih (fun i => g (i+1)) (by omega : j<n)

theorem nearby {x y : Config 17} (eq : x.1=y.1)
    (same : ∀ i : ℤ, -(t:ℤ)≤i → i≤(t:ℤ) → x.2 i=y.2 i) :
    run machine x t=none ↔ run machine y t=none := by
  induction t generalizing x y with
  | zero => simp [run]
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add,run_add machine y]
    change (step machine x).bind _=none ↔ (step machine y).bind _=none
    rw [stepView,stepView,eq,same 0 (by omega) (by omega)]
    cases act machine y.1 (y.2 0) with
    | none => exact Iff.rfl
    | some a =>
      apply ih (x:=advanceView x a) (y:=advanceView y a) rfl
      intro i lo hi
      dsimp only [advanceView]
      split
      · rw [same (i+1) (by omega) (by omega)]
      · rw [same (i + -1) (by omega) (by omega)]

theorem finite (a : Fin 4) (s : Fin 17) (le : t≤u) :
    run machine (input a s) t=none ↔ run machine (view (approx a s u)) t=none := by
  refine nearby rfl ?_
  intro i lo hi
  cases i with
  | negSucc j => exact (clipValue (fun k => pat a (.negSucc k)) (by omega : j<u)).symm
  | ofNat j =>
    change (j:ℤ)≤_ at hi
    cases j with
    | zero => rfl
    | succ j => exact (clipValue (fun k => pat a (.ofNat (k+1))) (by omega : j<u)).symm

theorem stops (a : Fin 4) (s : Fin 17) (reg : exc a s=false) :
    stopTime a s ≤ 2238 ∧ HaltAt (input a s) (stopTime a s) := by
  have f := facts a s
  rw [test,reg,Bool.false_or,Bool.and_eq_true] at f
  have g := join (t:=stopTime a s) (x:=approx a s (stopTime a s+1)) f.2
  refine ⟨of_decide_eq_true f.1,?_⟩
  rw [haltIff]
  have z := haltIff.mp g
  exact ⟨fun bad => z.1 ((finite a s (Nat.le_succ (stopTime a s))).mp bad),
    (finite a s (le_refl _)).mpr z.2⟩

end TM17.Beacon.Bare
#print axioms TM17.Beacon.Bare.odd
#print axioms TM17.Beacon.Bare.stops
