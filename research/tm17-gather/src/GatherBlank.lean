import GatherOrbit
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.FinCases
/-! All possible blank starts for the 69 completions of Gather17.
Every actual blank halt (if any) occurs by step 139. -/
set_option autoImplicit false
set_option maxRecDepth 7000
set_option maxHeartbeats 3400000
namespace TM17.Gather

def haltTime (s : Fin 17) : Option ℕ := match s with
  | 0 => some 138
  | 2 => some 2
  | 4 => some 0
  | 8 => some 139
  | 9 => some 1
  | 10 => some 16
  | 16 => some 3
  | _ => none

def HaltAt (M : Machine 17) (x : Config 17) (t : ℕ) :=
  ∃ y, run M x t=some y ∧ step M y=none

private theorem path (s : Fin 17) :
    (∃ t l, haltTime s=some t ∧ t≤139 ∧
      Go (table none) t (vacant s) ⟨4,l,false,[]⟩) ∨
    (∃ t k r, haltTime s=none ∧ (k=6 ∨ k=7) ∧
      Go (table none) t (vacant s) ⟨k,[],false,r⟩) := by
  fin_cases s
  · exact .inl ⟨138,[false,false,true,true,true,true,true,true,true,true,false],rfl,by decide,rfl⟩
  · exact .inr ⟨2,6,[false,false],rfl,.inl rfl,rfl⟩
  · exact .inl ⟨2,[false,false],rfl,by decide,rfl⟩
  · exact .inr ⟨7,7,[false,false,true],rfl,.inr rfl,rfl⟩
  · exact .inl ⟨0,[],rfl,by decide,rfl⟩
  · exact .inr ⟨2,6,[false,true],rfl,.inl rfl,rfl⟩
  · exact .inr ⟨0,6,[],rfl,.inl rfl,rfl⟩
  · exact .inr ⟨0,7,[],rfl,.inr rfl,rfl⟩
  · exact .inl ⟨139,[false,false,true,true,true,true,true,true,true,true,false],rfl,by decide,rfl⟩
  · exact .inl ⟨1,[false],rfl,by decide,rfl⟩
  · exact .inl ⟨16,[false,false,true,true,true,true,false],rfl,by decide,rfl⟩
  · exact .inr ⟨7,7,[false,false,false],rfl,.inr rfl,rfl⟩
  · exact .inr ⟨1,6,[false],rfl,.inl rfl,rfl⟩
  · exact .inr ⟨3,6,[false,false],rfl,.inl rfl,rfl⟩
  · exact .inr ⟨6,7,[false,false,true],rfl,.inr rfl,rfl⟩
  · exact .inr ⟨3,6,[false,false,true],rfl,.inl rfl,rfl⟩
  · exact .inl ⟨3,[false,false],rfl,by decide,rfl⟩

private theorem maxTime {M : Machine 17} {x y : Config 17} {t u : ℕ}
    (h : HaltAt M x t) (v : run M x u=some y) : u≤t := by
  obtain ⟨z,g,f⟩ := h
  have d : run M x (t+1)=none := by
    change (run M x t).bind _=none
    rw [g,Option.bind_some,f]
  by_contra! a
  rw [show u=t+1+(u-t-1) by omega,run_add,d] at v
  contradiction

private theorem drift (k : Fin 17) (r : Bits) (h : k=6 ∨ k=7) (t : ℕ) :
    Go (table none) t ⟨k,[],false,r⟩ ⟨k,[],false,one t r⟩ := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have move : Go (table none) 1 ⟨k,[],false,one t r⟩ ⟨k,[],false,one (t+1) r⟩ := by
      rcases h with rfl|rfl <;> rfl
    exact ih.plus move

theorem blankIff (o : Slot) (s : Fin 17) (t : ℕ) :
    HaltAt (table o) (blank s) t ↔ o=none ∧ haltTime s=some t ∧ t≤139 := by
  cases o with
  | some m =>
    refine iff_of_false ?_ (by simp)
    rintro ⟨⟨k,f⟩,_,no⟩
    change (if f 0 then (table (some m) k).2 else (table (some m) k).1).map _=none at no
    cases w : f 0 <;> rw [w] at no <;> fin_cases k <;> contradiction
  | none =>
    rw [←view_vacant]
    rcases path s with ⟨u,l,time,lo,go⟩ | ⟨u,k,r,time,h,go⟩
    · have stop : HaltAt (table none) (view (vacant s)) u := ⟨_,iterate_sound go,rfl⟩
      constructor
      · intro a
        have e := Nat.le_antisymm (maxTime stop a.choose_spec.1) (maxTime a (iterate_sound go))
        exact e.symm ▸ And.intro rfl (And.intro time lo)
      rintro ⟨_,eq,_⟩
      rw [time] at eq
      exact Option.some.inj eq ▸ stop
    refine iff_of_false ?_ (by simp [time])
    intro stop
    have := maxTime stop (iterate_sound (go.plus (drift k r h (t+1))))
    omega

end TM17.Gather
#print axioms TM17.Gather.blankIff
