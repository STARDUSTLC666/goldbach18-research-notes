import LatchGap
/-! All completions have a common common up to the first O0.
A first hit is independent of the action chosen at that slot. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
set_option maxRecDepth 11000
namespace TM17.Latch
abbrev Free := Option (Move 17)
def fill (f : Free) : Machine 17 :=
  fun s => if s=14 then (f,(machine 14).2) else machine s
def Safe (c : Config 17) := ¬(c.1=14 ∧ c.2 0=false)
def End (n : ℕ) := view (output (A n) (C n) [] [])
variable {x y : Config 17} {n k t : ℕ}

theorem oneStep (f : Free) (h : step machine x=some y) :
    step (fill f) x=some y ∧ Safe x := by
  have a : Safe x := by
    rintro ⟨e,b⟩
    unfold step at h
    rw [e,b] at h
    contradiction
  refine ⟨?_,a⟩
  unfold step fill
  by_cases e : x.1=14
  · have b : x.2 0=true := by cases eq : x.2 0; exact (a ⟨e,eq⟩).elim; rfl
    rw [ite_eq_left e,b]
    unfold step at h
    rwa [e,b] at h
  rw [ite_eq_right e]
  exact h

theorem common (f : Free) (h : run machine x t=some y) :
    run (fill f) x t=some y ∧
      ∀ i<t, ∃ v, run (fill f) x i=some v ∧ Safe v := by
  induction t generalizing y with
  | zero => exact ⟨h,by intros;omega⟩
  | succ t ih =>
    rw [run_add] at h
    cases e : run machine x t with
    | none => rw [e] at h;contradiction
    | some z =>
      rw [e,Option.bind_some] at h
      obtain ⟨g,r⟩ := ih e
      obtain ⟨j,a⟩ := oneStep f h
      refine ⟨?_,?_⟩
      · rw [run_add,g]
        exact j
      intro i hi
      by_cases u : i=t
      · exact ⟨z,u.symm ▸ g,a⟩
      exact r _ (by omega)

theorem hit (hn : 6≤n) (he : 2∣n) (w : First n k) :
    ∃ t, seedTime n+k<t ∧ run machine (seed n) t=some (End (n+2*k)) := by
  obtain ⟨i,hi,g⟩ := reachLane hn he w.2
  obtain ⟨j,hj,u⟩ := blocked (by omega) w.1
  refine ⟨seedTime n+(i+j),by omega,?_⟩
  rw [run_add,launch n hn he,Option.bind_some,run_add,g]
  exact iterate_sound (u [])

theorem eventual (hn : 6≤n) (he : 2∣n) :
    ∃ k t, First n k ∧ seedTime n+k<t ∧
      run machine (seed n) t=some (End (n+2*k)) ∧
      step machine (End (n+2*k))=none ∧
      ∀ f, run (fill f) (seed n) t=some (End (n+2*k)) ∧
        ∀ i<t, ∃ v, run (fill f) (seed n) i=some v ∧ Safe v := by
  obtain ⟨k,w⟩ := firstExists he
  obtain ⟨t,lo,h⟩ := hit hn he w
  exact ⟨k,t,w,lo,h,stop _ _ _ _,fun f => common f h⟩

theorem firstSix : First 6 46 := by
  have chk : ∀ i : Fin 46, Good (6+2*i.val) := by decide +kernel
  exact ⟨by decide +kernel,fun i h => chk ⟨i,h⟩⟩

theorem falseStop :
    Has 98 ∧ A 98=89 ∧ C 98=9 ∧
    ∃ t, run machine (seed 6) t=some (view (output 89 9 [] [])) ∧
      step machine (view (output 89 9 [] []))=none ∧
      ∀ f, run (fill f) (seed 6) t=some (view (output 89 9 [] [])) ∧
        ∀ i<t, ∃ v, run (fill f) (seed 6) i=some v ∧ Safe v := by
  obtain ⟨t,_,h⟩ := hit le_rfl (by decide) firstSix
  have a : A 98=89 := by decide +kernel
  have b : C 98=9 := by decide +kernel
  change run machine (seed 6) t=some (view (output (A 98) (C 98) [] [])) at h
  rw [a,b] at h
  exact ⟨⟨79,19,by decide,by decide,rfl⟩,a,b,t,h,stop _ _ _ _,fun f => common f h⟩

end TM17.Latch
#print axioms TM17.Latch.common
#print axioms TM17.Latch.eventual
#print axioms TM17.Latch.firstSix
#print axioms TM17.Latch.falseStop
