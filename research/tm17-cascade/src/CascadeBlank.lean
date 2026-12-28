import CascadeExample
/-! Blank-tape and totality checks for the fixed Cascade17 table. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 8000
namespace TM17.Cascade

abbrev Ray (x : Tape 17) : Prop :=
  ((x.s=1 ∨ x.s=4) ∧ x.here=false ∧ x.right=[]) ∨
  ((x.s=6 ∨ x.s=9) ∧ x.here=false ∧ x.left=[])

theorem enterRay (s : Fin 17) : ∃ x, iterate board (vacant s) 6=some x ∧ Ray x := by
  have h : ∀ i : Fin 17,
      ((iterate board (vacant i) 6).map (fun x => decide (Ray x)))=some true := by
    decide +kernel
  obtain ⟨x,hx,hr⟩ := Option.map_eq_some_iff.mp (h s)
  exact ⟨x,hx,of_decide_eq_true hr⟩

theorem rayStep {x : Tape 17} (h : Ray x) :
    ∃ y, finiteStep board x=some y ∧ Ray y := by
  obtain ⟨s,l,b,r⟩ := x
  change ((s=1 ∨ s=4) ∧ b=false ∧ r=[]) ∨ ((s=6 ∨ s=9) ∧ b=false ∧ l=[]) at h
  rcases h with ⟨hs,rfl,rfl⟩ | ⟨hs,rfl,rfl⟩
  · rcases hs with rfl | rfl
    · exact ⟨⟨1,false::l,false,[]⟩,rfl,Or.inl ⟨Or.inl rfl,rfl,rfl⟩⟩
    · exact ⟨⟨4,false::l,false,[]⟩,rfl,Or.inl ⟨Or.inr rfl,rfl,rfl⟩⟩
  · rcases hs with rfl | rfl
    · exact ⟨⟨6,[],false,true::r⟩,rfl,Or.inr ⟨Or.inl rfl,rfl,rfl⟩⟩
    · exact ⟨⟨9,[],false,false::r⟩,rfl,Or.inr ⟨Or.inr rfl,rfl,rfl⟩⟩

theorem rays (s : Fin 17) (i : ℕ) : ∃ x, iterate board (vacant s) (6+i)=some x ∧ Ray x := by
  induction i with
  | zero => exact enterRay s
  | succ i ih =>
    obtain ⟨x,hx,hr⟩ := ih
    obtain ⟨y,hy,h⟩ := rayStep hr
    refine ⟨y,?_,h⟩
    change (iterate board (vacant s) (6+i)).bind (finiteStep board)=some y
    rw [hx]
    exact hy

abbrev Miss (x : Tape 17) : Prop := x.here=false ∨ x.right[4]?.getD false=false

theorem miss (s : Fin 17) (t : ℕ) : ∃ x, iterate board (vacant s) t=some x ∧ Miss x := by
  by_cases lt : t<6
  · have h : ∀ i : Fin 17, ∀ j : Fin 6,
        ((iterate board (vacant i) j.val).map (fun x => decide (Miss x)))=some true := by
      decide +kernel
    obtain ⟨x,hx,hr⟩ := Option.map_eq_some_iff.mp (h s ⟨t,lt⟩)
    exact ⟨x,hx,of_decide_eq_true hr⟩
  obtain ⟨x,hx,hr⟩ := rays s (t-6)
  rw [show 6+(t-6)=t by omega] at hx
  exact ⟨x,hx,Or.inl (hr.elim (fun h => h.2.1) (fun h => h.2.1))⟩

theorem noBlankEntry (s : Fin 17) (t n : ℕ) (l r : Bits) :
    run board (blank s) t ≠ some (view (input n l r)) := by
  obtain ⟨x,hx,hm⟩ := miss s t
  rw [← view_vacant,iterate_sound hx]
  intro e
  rcases hm with h|h
  · have g : x.here=true := congrArg (fun c : Config 17 => c.2 0) (Option.some.inj e)
    exact Bool.false_ne_true (h.symm.trans g)
  · have g : x.right[4]?.getD false=true :=
      congrArg (fun c : Config 17 => c.2 5) (Option.some.inj e)
    exact Bool.false_ne_true (h.symm.trans g)

theorem total (c : Config 17) : step board c ≠ none := by
  have h : ∀ s, ∀ b, act board s b ≠ none := by decide +kernel
  intro e
  exact h c.1 (c.2 0) (Option.map_eq_none_iff.mp e)

end TM17.Cascade
#print axioms TM17.Cascade.rays
#print axioms TM17.Cascade.noBlankEntry
#print axioms TM17.Cascade.total
