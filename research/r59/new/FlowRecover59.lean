import FlowDevice59
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow59
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


variable {x y T r : ℕ}

theorem recovery (g : Good (x+1)) (l : Limit (x+1) r) (b : r≤2*(x+1)+2)
    (y : deadline x ≤ T) :
    meter x T=(Flow54.start (x+1),2*(x+1)+2-r) := by
  have m := (finish_by g).trans y
  have u : Flow54.start (x+1)+Flow40.march (2*(x+1)+2) 2 ≤ T := by
    unfold Flow54.start at m ⊢
    rw [Flow40.clock] at m
    exact m
  let n := T-Flow54.start (x+1)
  have a : Flow40.march (2*(x+1)+2) 2 ≤ n := by unfold n;omega
  rw [show T=Flow54.start (x+1)+n by unfold n;omega,restored g]
  rw [Flow58.sensor (Flow54.beginning g),show (x:ℤ)-↑(x+1:ℕ)= -1 by omega,
    Flow58.stable (by omega) (by decide) a,Flow58.ledger l b (by omega) (by decide),
    Flow58.exact_spark]

theorem calm (g : Good (x+1+1)) (y : deadline x ≤ T) : (meter x T).2 ≤ x+1 := by
  obtain ⟨r,a,b,v⟩ := first_success g
  rw [recovery g.prev v b y]
  dsimp
  omega

theorem loud (b : Broken (x+1)) (y : deadline x ≤ T) : (meter x T).2=2*(x+1)+1 := by
  rw [recovery b.1 (first_failed b) (by omega) y]
  dsimp

theorem prior (h : ∀ y < x, (sample y).2 ≤ y+1) : Good (x+1) := by
  by_contra a
  obtain ⟨j,l,b⟩ := broken_before a
  have := not_early b
  obtain ⟨y,rfl⟩ : ∃ y, j=y+1 := ⟨j-1,by omega⟩
  have z := h y (by omega)
  unfold sample at z
  rw [loud b le_rfl] at z
  omega

theorem first : Broken (x+1) ↔
    x+1 < (sample x).2 ∧ ∀ y < x, (sample y).2 ≤ y+1 := by
  constructor
  · intro b
    refine ⟨?_,fun y e => calm (fun j l => b.1 j (by omega)) le_rfl⟩
    unfold sample
    rw [loud b le_rfl]
    omega
  rintro ⟨d,h⟩
  have g := prior h
  exact ⟨g,fun z => d.not_ge (calm (g.next z) le_rfl)⟩

theorem finite_sample : FullNoRepeat ↔ ∀ x : ℕ, (sample x).2 ≤ x+1 := by
  constructor
  · exact fun a x => calm (raw_fresh.mp a _) le_rfl
  intro h
  apply raw_fresh.mpr
  intro k
  exact (prior (x:=k) (fun y _ => h y)).prev

theorem no_clock : FullNoRepeat ↔ ∀ x : ℕ, ∃ T, ∀ t ≥ T, (meter x t).2 ≤ x+1 := by
  constructor
  · exact fun a x => ⟨deadline x,fun _ => calm (raw_fresh.mp a _)⟩
  intro h
  apply raw_fresh.mpr
  intro k
  by_contra e
  obtain ⟨j,_,b⟩ := broken_before e
  have := not_early b
  obtain ⟨x,rfl⟩ : ∃ x, j=x+1 := ⟨j-1,by omega⟩
  obtain ⟨T,v⟩ := h x
  have z := v (max T (deadline x)) (le_max_left _ _)
  rw [loud b (le_max_right _ _)] at z
  omega
end New18.Room.Flow59

#print axioms New18.Room.Flow59.recovery
#print axioms New18.Room.Flow59.first
#print axioms New18.Room.Flow59.finite_sample
#print axioms New18.Room.Flow59.no_clock
