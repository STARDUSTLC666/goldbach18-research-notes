import Stride17
/-! Reduce all possible initial labels of this particular family to
four for the purpose of finding a sufficiently late actual halt. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM17.Recover.Stride
open Fold.Clock (Pays)
variable (q : Slot)
def Core (s : Fin 17) := s=3 ∨ s=8 ∨ s=10 ∨ s=16
def Outward (x : Tape 17) :=
  x.here=false ∧ (((x.s=6 ∨ x.s=7) ∧ x.left=[]) ∨ (x.s=9 ∧ x.right=[]))

theorem away {x : Tape 17} (h : Outward x) :
    ∃ y, finiteStep (table q) x=some y ∧ Outward y := by
  obtain ⟨s,l,b,r⟩ := x
  unfold Outward at h
  dsimp only at h
  obtain ⟨rfl,⟨hs,rfl⟩|⟨rfl,rfl⟩⟩ := h
  · rcases hs with rfl|rfl
    · exact ⟨_,rfl,rfl,.inl ⟨.inl rfl,rfl⟩⟩
    · exact ⟨_,rfl,rfl,.inl ⟨.inr rfl,rfl⟩⟩
  exact ⟨_,rfl,rfl,.inr ⟨rfl,rfl⟩⟩

theorem fourOrDrift (s : Fin 17) :
    Core s ∨ s=0 ∨ s=14 ∨
    ∃ y, Go (table q) 8 (vacant s) y ∧ Outward y := by
  have enum : ∀ a : Fin 17, a=3 ∨ a=8 ∨ a=10 ∨ a=16 ∨ a=0 ∨ a=14 ∨
      a=6 ∨ a=1 ∨ a=4 ∨ a=5 ∨ a=12 ∨ a=13 ∨ a=15 ∨ a=7 ∨ a=11 ∨ a=2 ∨ a=9 := by
    decide +kernel
  rcases enum s with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact .inl (.inl rfl)
  · exact .inl (.inr (.inl rfl))
  · exact .inl (.inr (.inr (.inl rfl)))
  · exact .inl (.inr (.inr (.inr rfl)))
  · exact .inr (.inl rfl)
  · exact .inr (.inr (.inl rfl))
  all_goals
    right; right; right
    refine ⟨_,rfl,rfl,?_⟩
    first | exact .inl ⟨.inl rfl,rfl⟩ | exact .inl ⟨.inr rfl,rfl⟩ | exact .inr ⟨rfl,rfl⟩

theorem live {s : Fin 17} {y : Tape 17} (f : Go (table q) 8 (vacant s) y)
    (h : Outward y) (t : ℕ) : ¬Rows.HaltAt (table q) (blank s) t := by
  have always (u : ℕ) : ∃ z, Go (table q) (8+u) (vacant s) z ∧ Outward z := by
    induction u with
    | zero => exact ⟨y,f,h⟩
    | succ u ih =>
      obtain ⟨x,g,p⟩ := ih
      obtain ⟨z,i,a⟩ := away q p
      exact ⟨z,g.plus (show Go (table q) 1 x z from i),a⟩
  obtain ⟨_,g,_⟩ := always t
  have path := iterate_sound g
  rw [view_vacant] at path
  rintro ⟨z,b,a⟩
  have died : run (table q) (blank s) (t+1)=none := by
    change (run (table q) (blank s) t).bind _=none
    rw [b,Option.bind_some,a]
  rw [show 8+t=t+1+7 by omega,run_add,died] at path
  contradiction

theorem delay {s d : Fin 17} {n : ℕ}
    (link : step (table q) (blank d)=some (blank s))
    (h : Pays (Label.number (table q) s) n) : Pays (Label.number (table q) d) n := by
  obtain ⟨t,stop,le⟩ := h
  obtain ⟨x,hx,e⟩ := (Label.halted _ _ _).mp stop
  refine ⟨1+t,(Label.halted _ _ _).mpr ⟨x,?_,e⟩,by omega⟩
  rw [run_add]
  change (step (table q) (blank d)).bind _=_
  rw [link,Option.bind_some,hx]

theorem reduced (n : ℕ) :
    (∃ s, Pays (Label.number (table q) s) n) ↔
    ∃ s, Core s ∧ Pays (Label.number (table q) s) n := by
  constructor
  · rintro ⟨s,h⟩
    rcases fourOrDrift q s with d|rfl|rfl|⟨y,a,b⟩
    · exact ⟨s,d,h⟩
    · exact ⟨8,.inr (.inl rfl),delay q (by simp [step,table,blank]) h⟩
    · exact ⟨3,.inl rfl,delay q (by simp [step,table,blank]) h⟩
    obtain ⟨t,e,_⟩ := h
    exact (live q a b t ((Label.halted _ _ _).mp e)).elim
  rintro ⟨s,_,h⟩
  exact ⟨s,h⟩

theorem early {s : Fin 17} (c : Core s) :
    ∃ t≤5, Rows.HaltAt (table none) (blank s) t := by
  rw [←view_vacant]
  rcases c with rfl|rfl|rfl|rfl
  · exact ⟨2,by decide,_,iterate_sound (x:=vacant 3) (y:=⟨16,[true,false],false,[]⟩) rfl,rfl⟩
  · exact ⟨5,by decide,_,iterate_sound (x:=vacant 8)
      (y:=⟨16,[true,false,true,true,false],false,[]⟩) rfl,rfl⟩
  · exact ⟨3,by decide,_,iterate_sound (x:=vacant 10)
      (y:=⟨16,[true,false,true],false,[]⟩) rfl,rfl⟩
  exact ⟨0,by decide,_,rfl,rfl⟩

theorem screen {n : ℕ} (bad : Rows.Bad n) :
    (∃ slot s, Pays (Label.number (table slot) s) n) ↔
      ∃ a : Move 17, ∃ s, Core s ∧ Pays (Label.number (table (some a)) s) n := by
  constructor
  · rintro ⟨slot,s,h⟩
    obtain ⟨i,c,g⟩ := (reduced slot n).mp ⟨s,h⟩
    cases slot with
    | some a => exact ⟨a,i,c,g⟩
    | none =>
      obtain ⟨t,k,r⟩ := g
      obtain ⟨u,l,j⟩ := early c
      have := Fold.Clock.unique k ((Label.halted _ _ _).mpr j)
      exact (Fold.shortRange (by omega) bad).elim
  rintro ⟨a,s,_,g⟩
  exact ⟨some a,s,g⟩

end TM17.Recover.Stride
#print axioms TM17.Recover.Stride.fourOrDrift
#print axioms TM17.Recover.Stride.reduced
#print axioms TM17.Recover.Stride.screen
