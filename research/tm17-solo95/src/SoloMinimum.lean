import SoloSpec
/-! From any of the 17 initial states on a blank tape, if we see
M then every cell strictly to its left is zero. A standard point with p ≥ 1 requires
a 1 at distance p to the left. Thus a single initial 1 is optimal. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 6000
namespace TM17.Solo.Minimum

def clear (l : Bits) := l.all (fun b => !b) = true
instance (l : Bits) : Decidable (clear l) := by unfold clear;infer_instance

theorem tail {l : Bits} (h : clear l) : clear l.tail := by
  cases l <;> simp_all [clear]

theorem head {l : Bits} (h : clear l) : l[0]?.getD false=false := by
  cases l <;> simp_all [clear]

theorem cons {l : Bits} (h : clear l) : clear (false::l) := by
  simpa [clear] using h

theorem all {l : Bits} (h : clear l) (j : ℕ) : l[j]?.getD false=false := by
  induction j generalizing l with
  | zero => exact head h
  | succ j ih =>
    have t := ih (tail h)
    simpa only [List.getElem?_tail] using t

def safe (x : Tape 17) : Prop := x.s≠12 ∨ clear x.left
def stable (x : Tape 17) : Prop := x.here=false ∧
  ((x.s=7 ∧ x.left=[]) ∨
   ((x.s=0 ∨ x.s=5 ∨ x.s=11 ∨ x.s=13) ∧ x.right=[]) ∨
   ((x.s=1 ∨ x.s=12) ∧ clear x.left ∧ clear x.right))
instance (x : Tape 17) : Decidable (safe x) := by unfold safe;infer_instance
instance (x : Tape 17) : Decidable (stable x) := by unfold stable;infer_instance

theorem closed {x : Tape 17} (h : stable x) :
    safe x ∧ ∃ y, finiteStep table x=some y ∧ stable y := by
  rcases x with ⟨s,l,b,r⟩
  unfold stable at h
  dsimp only at h
  obtain ⟨rfl,⟨rfl,rfl⟩|⟨states,rfl⟩|⟨states,hl,hr⟩⟩ := h
  · exact ⟨.inl (by dsimp only;decide),_,rfl,rfl,.inl ⟨rfl,rfl⟩⟩
  · rcases states with rfl|rfl|rfl|rfl <;>
      refine ⟨.inl (by dsimp only;decide),_,rfl,rfl,.inr (.inl ⟨by dsimp [moveTape];decide,rfl⟩)⟩
  rcases states with rfl|rfl
  · exact ⟨.inr hl,_,rfl,head hl,.inr (.inr ⟨.inr rfl,tail hl,cons hr⟩)⟩
  exact ⟨.inr hl,_,rfl,head hr,.inr (.inr ⟨.inl rfl,cons hl,tail hr⟩)⟩

def check : ℕ → Tape 17 → Bool
  | 0,x => decide (stable x)
  | n+1,x => decide (safe x) && (decide (stable x) ||
      match finiteStep table x with
      | none => false
      | some y => check n y)

theorem verified : ∀ s : Fin 17, check 17 (vacant s)=true := by decide +kernel

def ok (x : Tape 17) := ∃ n, check n x=true

theorem ready {x : Tape 17} (a : ok x) : safe x ∧ ∃ y, finiteStep table x=some y ∧ ok y := by
  by_cases s : stable x
  · obtain ⟨u,y,g,h⟩ := closed s
    exact ⟨u,y,g,0,decide_eq_true h⟩
  obtain ⟨_|n,h⟩ := a
  · exact (s (of_decide_eq_true h)).elim
  rw [check,Bool.and_eq_true,decide_eq_true_eq,decide_eq_false s,Bool.false_or] at h
  refine ⟨h.1,?_⟩
  have g := h.2
  cases eq : finiteStep table x with
  | none => rw [eq] at g; contradiction
  | some y =>
    rw [eq] at g
    exact ⟨y,rfl,n,g⟩

theorem invariant (s : Fin 17) (t : ℕ) :
    ∃ x, ok x ∧ run table (blank s) t=some (view x) := by
  induction t with
  | zero => exact ⟨vacant s,⟨17,verified s⟩,congrArg some (view_vacant s).symm⟩
  | succ t ih =>
    obtain ⟨x,h,g⟩ := ih
    obtain ⟨_,y,f,r⟩ := ready h
    refine ⟨y,r,?_⟩
    rw [run_add,g,Option.bind_some]
    exact iterate_sound (show Go table 1 x y from f)

theorem marker (p q : ℕ) (l r : Bits) :
    (view (point p q l r)).2 (.negSucc (p-1))=true := by
  change ((one (p-1) (false::true::false::false::l)).tail[p-1]?).getD false=true
  rw [List.getElem?_tail,read_rep]
  right
  rw [show p-1+1-(p-1)=1 by omega]
  exact ⟨by omega,rfl⟩

theorem noBlank (s : Fin 17) (t p q : ℕ) (l r : Bits) :
    run table (blank s) t ≠ some (view (point p q l r)) := by
  obtain ⟨x,h,g⟩ := invariant s t
  intro hit
  have e := Option.some.inj (g.symm.trans hit)
  have state : x.s=12 := congrArg Prod.fst e
  have a := (ready h).1.resolve_left (not_not.mpr state)
  have b := marker p q l r
  rw [←e] at b
  exact Bool.false_ne_true ((all a (p-1)).symm.trans b)

theorem optimal :
    run table seed 77=some (row 6) ∧
    ∀ s : Fin 17, ∀ t, run table (blank s) t ≠ some (row 6) :=
  ⟨boot,fun s t => noBlank s t 3 3 [] []⟩

end TM17.Solo.Minimum
#print axioms TM17.Solo.Minimum.verified
#print axioms TM17.Solo.Minimum.noBlank
#print axioms TM17.Solo.Minimum.optimal
