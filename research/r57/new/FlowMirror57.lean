import FlowRepeat57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {A B : Finset ℕ}

noncomputable def mirrored (k x : ℕ) : Finset ℕ := by
  classical
  exact (range (later k 1)).filter fun t => ∃ j, 3*x ≤ j ∧ j < 6*x ∧
    later k j ≤ t ∧ t+(8*x+2) ≤ later k j + drag j

lemma old_time (g : Good (6*x)) (a : 3*x ≤ j) (h : j < 6*x) (v : u+(8*x+2) ≤ drag j) :
    Flow54.start j+u∈times x ∧ Flow54.start j+u+(8*x+2)<Flow54.start (6*x) := by
  classical
  have d := (diagonal (g.mono h.le) (by omega)).stops
  rw [show later j j=Flow54.start j by simp [later,atRow,Flow54.start]] at d
  have y : Flow54.start (j+1)≤ Flow54.start (6*x) := Flow44.time_le h
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),j,a,h,by omega,by omega⟩,by omega⟩

lemma new_time (e : 6*x ≤ k) (a : 3*x ≤ j) (h : j < 6*x) (v : u+(8*x+2) ≤ drag j) :
    later k j+u∈mirrored k x ∧ later k (6*x) < later k j+u ∧
      later k j+u+(8*x+2)<later k 1 := by
  classical
  have y := ordered (show 0 < 1 by decide) (show 1 < j by omega) (show j ≤ k by omega)
  have z := ordered (show 0 < j by omega) h e
  exact ⟨mem_filter.mpr ⟨mem_range.mpr (by omega),j,a,h,by omega,by omega⟩,by omega,by omega⟩

lemma shared (b : Broken k) (e : 6*x ≤ k) (a : 3*x ≤ j) (h : j < 6*x)
    (v : u+n ≤ drag j) : word (Flow54.start j+u) n=word (later k j+u) n := by
  have g := b.1.mono (show j+1≤k by omega)
  have y := compare_rows (diagonal g.prev (by omega)) (failed b (by omega) (by omega)) (by omega)
  have z : drag j < Flow56.length j j := by
    have d := (diagonal_first g (by omega)).2.1
    unfold Flow56.length;omega
  apply equal_word
  intro i l
  rw [Nat.add_assoc,Nat.add_assoc (later k j),
    ←show later j j=Flow54.start j by simp [later,atRow,Flow54.start],(y.same (u+i) (by omega)).1]

theorem catalog_mirror (b : Broken k) (e : 6*x ≤ k) (l : n ≤ 8*x+2) :
    catalog (times x) n = catalog (mirrored k x) n := by
  classical
  ext W
  constructor
  · intro v
    obtain ⟨t,h,rfl⟩ := mem_image.mp v
    obtain ⟨j,a,c,s,y⟩ := (mem_filter.mp h).2
    let u := t-Flow54.start j
    rw [show t=Flow54.start j+u by unfold u;omega]
    exact mem_image.mpr ⟨later k j+u,
      (new_time e a c (show u+(8*x+2)≤drag j by unfold u;omega)).1,
      (shared b e a c (by unfold u;omega)).symm⟩
  intro v
  obtain ⟨t,h,rfl⟩ := mem_image.mp v
  obtain ⟨j,a,c,s,y⟩ := (mem_filter.mp h).2
  let u := t-later k j
  rw [show t=later k j+u by unfold u;omega]
  exact mem_image.mpr ⟨Flow54.start j+u,
    (old_time (b.1.mono e) a c (show u+(8*x+2)≤drag j by unfold u;omega)).1,
    shared b e a c (by unfold u;omega)⟩

theorem special_mirror (b : Broken k) (e : 6*x ≤ k) (l : n ≤ 8*x+1) :
    special (times x) n = special (mirrored k x) n := by
  unfold special side
  rw [catalog_mirror b e (show n ≤ 8*x+2 by omega),
    catalog_mirror b e (show n+1 ≤ 8*x+2 by omega)]

/-- A single signal row must contain an exact copy of the entire
binary language selected across a band of earlier diagonal scans. -/
theorem at_signal (z : short T) (c : pos T=k) (e : 6*x ≤ k) :
    (∀ t∈mirrored k x, Flow54.start k ≤ later k (6*x) ∧
      later k (6*x)<t ∧ t+(8*x+2)<T) ∧
    (∀ n≤8*x+2, catalog (times x) n = catalog (mirrored k x) n) ∧
    (∀ n, 7*x+1 ≤ n → n ≤ 8*x+1 → x^2 ≤ (special (mirrored k x) n).card) ∧
    x^3 ≤ (catalog (mirrored k x) (8*x+1)).card := by
  classical
  have y := (short_iff _).mp z
  have b := Flow54.forced y (by decide) c
  have d := b.1.mono e
  refine ⟨?_,fun _ l => catalog_mirror b e l,?_,?_⟩
  · intro t h
    obtain ⟨j,a,r,w,v⟩ := (mem_filter.mp h).2
    have l := new_time e a r (show t-later k j+(8*x+2) ≤ drag j by omega)
    have q := y.2
    have m := Flow54.unique_echo y (Flow54.simultaneous b (by decide : 0 < 1) (by omega)).1 (by decide)
    exact ⟨by unfold later atRow Flow54.start;omega,by omega,by omega⟩
  · intro n l v
    rw [←special_mirror b e v]
    exact many_special d l v
  rw [←catalog_mirror b e (show 8*x+1≤8*x+2 by omega)]
  exact cubic d

end New18.Room.Flow57
#print axioms New18.Room.Flow57.shared
#print axioms New18.Room.Flow57.catalog_mirror
#print axioms New18.Room.Flow57.special_mirror
#print axioms New18.Room.Flow57.at_signal
