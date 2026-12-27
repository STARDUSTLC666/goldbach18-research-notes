import MoveLanes
/-! All three-direction words at arbitrary fixed positive spacings.
The finite kernel witnesses handle only the smallest alternating words. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 18000
namespace New18.Motion
variable {i j : ℕ}

def smallAt (i j : ℕ) (a : Bool) :=
  let xs := if a then
      [145,21,21,2,2, 21,21,2,1, 143,2,1, 2,1, 1]
    else [20,20,56,56,23, 19,19,55,23, 18,18,23, 17,17, 16]
  xs[((i-1)*(12-i))/2 + (j-1)]?.getD 0

lemma smallCheck : ∀ i j : Fin 7, ∀ a : Bool, 0<i.val → 0<j.val → i.val+j.val≤6 →
    let s := smallAt i.val j.val a
    s≤145 ∧ direction s=a ∧ direction (s+i.val)=(!a) ∧
      direction (s+i.val+j.val)=a := by decide +kernel

lemma short_alt (hi : 0<i) (hj : 0<j) (b : i+j≤6) (a : Bool) : Word i j a (!a) a := by
  obtain ⟨h,x,y,z⟩ := smallCheck ⟨i,by omega⟩ ⟨j,by omega⟩ a hi hj b
  exact ⟨_,initial (h.trans (by decide)),(direction_ok _).trans x,(direction_ok _).trans y,
    (direction_ok _).trans z⟩

theorem double_turn (hi : 0<i) (hj : 0<j) (g : Early (extent i j)) (a : Bool) :
    Word i j a (!a) a := by
  by_cases b : i+j≤6
  · exact short_alt hi hj b a
  let n := 2*((i+j-3)/2)
  have d : n+3 ≤ i+j ∧ i+j ≤ n+4 := by unfold n;omega
  have h : 4≤n := by omega
  obtain ⟨s,r⟩ := lanes_of (g.less (show n≤extent i j by unfold extent;omega)) h
    (by unfold n;omega)
  cases a
  · by_cases m : i=1
    · exact ⟨s+2*n+2,r.awake h (by omega),r.second _ (by omega) (by omega),
        r.third _ (by omega) (by omega),r.fourth _ (by omega) (by omega)⟩
    exact ⟨s+3*n+5-(i+j),r.awake h (by omega),r.second _ (by omega) (by omega),
      r.third _ (by omega) (by omega),r.fourth _ (by omega) (by omega)⟩
  by_cases m : i=1
  · exact ⟨s+n,r.awake h (by omega),r.first _ (by omega) (by omega),
      r.second _ (by omega) (by omega),r.third _ (by omega) (by omega)⟩
  exact ⟨s+2*n+3-(i+j),r.awake h (by omega),r.first _ (by omega) (by omega),
    r.second _ (by omega) (by omega),r.third _ (by omega) (by omega)⟩

theorem triple (hi : 0<i) (hj : 0<j) (g : Early (extent i j))
    (a b c : Bool) : Word i j a b c := by
  by_cases w : a=b ∨ b=c
  · exact single_turn hi hj g a b c w
  have h : b=(!a) ∧ c=a := by cases a <;> cases b <;> cases c <;> simp_all
  rw [h.1,h.2]
  exact double_turn hi hj g a

theorem huge_triples (hi : 0<i) (hj : 0<j) (d : i+j≤180000002)
    (a b c : Bool) : Word i j a b c :=
  triple hi hj (fun n l e u => finiteGB e u (by unfold extent at l;omega)) a b c

theorem all_spacings :
    FullNoRepeat ↔ ∀ i j, 0<i → 0<j → ∀ a b c, Word i j a b c := by
  constructor
  · exact fun nr _ _ hi hj => triple hi hj (fun n _ => full_equivalence.mp nr n)
  intro w
  rw [full_equivalence]
  by_contra ng
  obtain ⟨n,h⟩ := exists_first_bad ng
  have := h.1
  have := h.2.1
  obtain ⟨k,rfl⟩ : ∃ k, n=2*k+4 := ⟨(n-4)/2,by omega⟩
  obtain ⟨s,_,_,x,y⟩ := w (Tick.schedule (k+1)+1) 1 (by omega) (by decide)
    true true true
  have z := (alarm_iff (s+(Tick.schedule (k+1)+1))).mpr ⟨k,h,by omega⟩
  exact z.1 (x.trans y.symm)

theorem gb_triples : GB ↔
    ∀ i j, 0<i → 0<j → ∀ a b c, ∃ s, move s=a ∧ move (s+i)=b ∧ move (s+i+j)=c := by
  constructor
  · intro g i j h l a b c
    obtain ⟨s,_,v⟩ := all_spacings.mp (full_equivalence.mpr g) i j h l a b c
    exact ⟨s,v⟩
  intro w
  apply full_equivalence.mp
  intro x y l e
  obtain ⟨k,h,b,_⟩ := Tick.collision_iff l |>.mp e
  obtain ⟨s,_,u,v⟩ := w (x+1) 1 (by omega) (by decide) true true true
  exact ((alarm_iff _).mpr ⟨k,h,by omega⟩).1 (u.trans v.symm)

theorem no_triple_alarm (hi : 0<i) (hj : 0<j) (d : i+j≤180000002)
    (f : Bool → Bool → Bool → Prop)
    (sound : ∀ t, f (move t) (move (t+i)) (move (t+i+j)) → alarm t) :
    ∀ a b c, ¬f a b c := by
  intro a b c h
  obtain ⟨s,v,x,y,z⟩ := huge_triples hi hj d a b c
  exact v (sound _ (by rwa [x,y,z]))
end New18.Motion
#print axioms New18.Motion.smallCheck
#print axioms New18.Motion.huge_triples
#print axioms New18.Motion.all_spacings
#print axioms New18.Motion.gb_triples
#print axioms New18.Motion.no_triple_alarm
