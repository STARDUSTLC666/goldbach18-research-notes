import WeaveHoles
/-! Only the O0 and Q0 slots vary here. If either slot is empty,
every blank start stops within eleven steps or runs forever without
reaching a standard input. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.Weave.Holes
variable {w : Wiring} (hole : w.edge=none ∨ w.last=none) (s : Fin 17)

theorem viewRun (t : ℕ) :
    run (table w) (blank s) t=(iterate (table w) (vacant s) t).map view := by
  induction t with
  | zero => rw [←view_vacant];rfl
  | succ t ih =>
    rw [run_add,ih]
    change _=((iterate _ _ t).bind (finiteStep _)).map view
    cases iterate (table w) (vacant s) t with
    | none => rfl
    | some x =>
      change step (table w) (view x)=(finiteStep (table w) x).map view
      change (act _ x.s x.here).map _=((act _ x.s x.here).map (moveTape x)).map view
      cases act (table w) x.s x.here with
      | none => rfl
      | some m => exact congrArg some (moveTape_view x m).symm

include hole

theorem start : cert w 11 (vacant s) := by
  rcases w with ⟨o,q⟩
  change o=none ∨ q=none at hole
  rcases hole with rfl|rfl
  · exact checked false q s
  · exact checked true o s

theorem seen {t : ℕ} {x : Tape 17} (h : Go (table w) t (vacant s) x) : visible x :=
  here (sound (start hole s) h)

theorem noPair (p q t : ℕ) (l r : Bits) :
    run (table w) (blank s) t ≠ some (view (pair p q l r)) := by
  rw [viewRun]
  intro e
  obtain ⟨x,h,g⟩ := Option.map_eq_some_iff.mp e
  have u := ((seen hole s h).1 (congrArg Prod.fst g)).1
  change (view x).2 0=false at u
  rw [g] at u
  contradiction

theorem noTrial (p q t : ℕ) (hq : 1≤q) (l r : Bits) :
    run (table w) (blank s) t ≠ some (view (trial p l (field q r))) := by
  obtain ⟨q,rfl⟩ : ∃ j, q=j+1 := ⟨q-1,by omega⟩
  rw [viewRun]
  intro e
  obtain ⟨x,h,g⟩ := Option.map_eq_some_iff.mp e
  have u : (view x).2 2=false := (seen hole s h).2 (congrArg Prod.fst g)
  rw [g] at u
  contradiction

theorem noLaunch (p t : ℕ) (hp : 1≤p) (l r : Bits) :
    run (table w) (blank s) t ≠ some (view (single p l r)) := by
  obtain ⟨p,rfl⟩ : ∃ j, p=j+1 := ⟨p-1,by omega⟩
  rw [viewRun]
  intro e
  obtain ⟨x,h,g⟩ := Option.map_eq_some_iff.mp e
  have u : ¬((view x).2 1=true ∧ (view x).2 2=true) :=
    ((seen hole s h).1 (congrArg Prod.fst g)).2
  rw [g] at u
  exact u ⟨rfl,rfl⟩

theorem deadline :
    (∃ t, run (table w) (blank s) t=none) ↔ run (table w) (blank s) 11=none := by
  refine ⟨?_,fun h => ⟨11,h⟩⟩
  rintro ⟨t,h⟩
  rw [viewRun]
  cases g : iterate (table w) (vacant s) 11 with
  | none => rfl
  | some x =>
    have h0 : cert w 0 x := sound (start hole s) g
    have ongoing (k : ℕ) : ∃ y, Go (table w) (11+k) (vacant s) y ∧ cert w 0 y := by
      induction k with
      | zero => exact ⟨x,g,h0⟩
      | succ k ih =>
        obtain ⟨y,a,b⟩ := ih
        obtain ⟨z,p,d⟩ := stays b
        exact ⟨z,a.plus (show Go (table w) 1 y z from p),d⟩
    obtain ⟨y,a,_⟩ := ongoing t
    have z := iterate_sound a
    rw [view_vacant,Nat.add_comm,run_add,h] at z
    contradiction

end TM17.Weave.Holes
#print axioms TM17.Weave.Holes.noPair
#print axioms TM17.Weave.Holes.noTrial
#print axioms TM17.Weave.Holes.noLaunch
#print axioms TM17.Weave.Holes.deadline
