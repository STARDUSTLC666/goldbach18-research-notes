import C41Final
namespace Goldbach18F12.Clean34.Low41
open Boot37 Ctrl38 Room39 Blank40

variable {k m : ℕ} {M : Machine k} {X z β : Fin k} {b r : Bool}
variable (c : Fresh12Clean M) (leg : Legal c z)
variable (boot : reaches M (β,fun _ => false) (pair c.qO 2 2))
variable (e : act M c.qO false = some (b,r,X))
variable (sparse : Sparse c X z β)

theorem low_source {s : Fin k} (h : Sparse c X z β) (t : Need c z β s false) :
    s ∈ base c ∨ s=X ∨ s=z := by
  by_contra! bad
  exact h s bad.1 bad.2.1 (free_of_reserved c (by simp [bad.1,bad.2.2]) t)

theorem high_active {s : Fin k} (a : s ∉ base c) (t : Need c z β s true) :
    Active M c.qO z β s true := by
  rcases t with h|h
  · simp [base] at a
    simp [Reserved,Boot37.inner] at h
    grind
  · exact h

include leg boot

theorem all_outer_low (n : k ≤ 15) {s : Fin k} (out : s ∉ base c) :
    Active M c.qO z β s false ↔ s ≠ z := by
  constructor
  · intro h t
    subst s
    obtain ⟨_,_,_,bad⟩ := h.perform
    change (M z).1 = _ at bad
    rw [leg.stop] at bad
    contradiction
  intro nz
  obtain ⟨_,_,X,o,_⟩ := external_first c leg
  by_cases g : s=X
  · subst s
    exact (three_active c leg β o).2.2
  exact must_Y0 c leg boot n o (by simp [ExtraState,g,nz,out])

include e sparse

theorem sparse_min : 16 ≤ k := by
  by_contra! low
  obtain ⟨Y,h⟩ := extra_exists c leg boot X
  have hit := must_Y0 c leg boot (by omega) e h
  simp [ExtraState] at h
  exact sparse Y (by grind) (by grind) hit

/-- For a machine with one active exterior zero source, even a target-aware
identification with fifteen labels has to clash in some required column. -/
theorem sparse_conflict (f : Fin k → Fin m) (small : m < 16) :
    ∃ s t a, f s = f t ∧ Need c z β s a ∧ Need c z β t a ∧
      redirect f (act M s a) ≠ redirect f (act M t a) := by
  classical
  by_contra! good
  obtain ⟨N,sim⟩ := Ctrl38.assemble c f good
  let allow (v : Fin m) := v ∈ (base c).map f ∨ v=f X ∨ v=f z
  let cut : Machine m := fun v => (if allow v then (N v).1 else none,(N v).2)
  have model : Models c z β f cut := by
    intro s a h
    cases a
    · have ok : allow (f s) := by
        rcases low_source c sparse h with w|g|g
        · exact .inl (List.mem_map.mpr ⟨s,w,rfl⟩)
        · exact .inr (.inl (congrArg f g))
        · exact .inr (.inr (congrArg f g))
      rw [←sim _ _ h]
      simp [act,cut,ok]
    · exact sim s true h
  let d := renamed c f model
  have life : Legal d (f z) := sim_legal c f model leg
  have go : reaches cut (f β,fun _ => false) (pair d.qO 2 2) :=
    sim_hit c f model (.inl ⟨rfl,rfl⟩) boot
  obtain ⟨Y,y⟩ := extra_exists d life go (f X)
  have absent : ¬allow Y := by
    change ¬(Y ∈ base d ∨ Y=f X ∨ Y=f z)
    simp [ExtraState] at y
    grind
  have o := model c.qO false (.inr (three_active c leg β e).1)
  rw [e] at o
  have alive := must_Y0 d life go (by omega) (X:=f X) (b:=b) (r:=r) o y
  obtain ⟨_,_,_,u⟩ := alive.perform
  simp [act,cut,absent] at u

theorem sparse_columns (n : k ≤ 16) {Y T : Fin k} (ne : Y ≠ T) :
    ∃ a, Need c z β Y a ∧ Need c z β T a ∧
      redirect (collapse Y T) (act M Y a) ≠ redirect (collapse Y T) (act M T a) := by
  obtain ⟨f,h⟩ := quotient_map ne
  obtain ⟨s,t,a,st,u,v,d⟩ := sparse_conflict c leg boot e sparse f (by omega)
  have snt : s ≠ t := by intro eq;apply d;rw [eq]
  have eq := (h s t).mp st
  have cl := mt (redirect_congr h).mpr d
  have alternatives : s=Y ∧ t=T ∨ s=T ∧ t=Y := by
    unfold collapse at eq
    split_ifs at eq <;> grind
  rcases alternatives with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact ⟨a,u,v,cl⟩
  · exact ⟨a,v,u,Ne.symm cl⟩

theorem sparse_high (n : k ≤ 16) {Y T : Fin k} (y : ExtraState c X z Y) (ne : Y ≠ T) :
    Active M c.qO z β Y true ∧ Need c z β T true ∧
      redirect (collapse Y T) (act M Y true) ≠ redirect (collapse Y T) (act M T true) := by
  obtain ⟨a,u,v,w⟩ := sparse_columns c leg boot e sparse n ne
  simp [ExtraState] at y
  cases a
  · have q := low_source c sparse u
    grind
  · exact ⟨high_active c (by grind) u,v,w⟩

theorem all_outer_high (n : k ≤ 16) {s : Fin k} (out : s ∉ base c) :
    Active M c.qO z β s true ∧ (Active M c.qO z β s false ↔ s=X) := by
  obtain ⟨Y,y⟩ := extra_exists c leg boot X
  constructor
  · by_cases eq : Y=s
    · subst s
      have nz : Y ≠ z := fun h => y (by rw [h];simp)
      exact (sparse_high c leg boot e sparse n y nz).1
    exact high_active c out (sparse_high c leg boot e sparse n y eq).2.1
  · exact ⟨fun h => not_not.mp (fun w => sparse s out w h),
      fun h => h.symm ▸ (three_active c leg β e).2.2⟩

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.all_outer_low
#print axioms Goldbach18F12.Clean34.Low41.sparse_min
#print axioms Goldbach18F12.Clean34.Low41.sparse_conflict
#print axioms Goldbach18F12.Clean34.Low41.all_outer_high
