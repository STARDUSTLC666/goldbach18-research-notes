import RelayCycle
/-! Exhaust the 17 blank starts of this table. Task-specific adaptation
of JumpBlank (R89) to Relay. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 10000
namespace TM17.Relay.Blank

variable (s : Fin 17) {t : ℕ}

def drift (x : Tape 17) :=
  x.here=false ∧ x.s≠1 ∧ ∃ b d : Bool, act table x.s false=some (b,d,x.s) ∧
    (if d then x.right else x.left)=[]
instance (x : Tape 17) : Decidable (drift x) := by unfold drift; infer_instance

def good (t : ℕ) (y : Option (Tape 17)) : Prop :=
  match y with
  | none => True
  | some x => (x.s=1 → x.right[0]?.getD false=false) ∧ (6≤t → drift x)
instance (y : Option (Tape 17)) : Decidable (good t y) := by
  cases y <;> unfold good <;> infer_instance

theorem finite : ∀ s : Fin 17, ∀ t : Fin 7,
    good t.val (iterate table (vacant s) t.val) := by decide +kernel

theorem escapes {x : Tape 17} (h : drift x) :
    ∃ y, finiteStep table x=some y ∧ drift y := by
  obtain ⟨s,l,c,r⟩ := x
  obtain ⟨rfl,hs,b,d,a,h⟩ := h
  change (table s).1=some (b,d,s) at a
  cases d
  · change l=[] at h
    subst l
    refine ⟨⟨s,[],false,b::r⟩,?_,rfl,hs,b,false,a,rfl⟩
    change (table s).1.map _=_
    rw [a];rfl
  · change r=[] at h
    subst r
    refine ⟨⟨s,b::l,false,[]⟩,?_,rfl,hs,b,true,a,rfl⟩
    change (table s).1.map _=_
    rw [a];rfl

theorem all (t : ℕ) : good t (iterate table (vacant s) t) := by
  induction t with
  | zero => exact finite s 0
  | succ t ih =>
    by_cases small : t+1<7
    · exact finite s ⟨t+1,small⟩
    change good _ ((iterate table (vacant s) t).bind (finiteStep _))
    cases h : iterate table (vacant s) t with
    | none => exact True.intro
    | some x =>
      rw [h] at ih
      obtain ⟨y,g,u⟩ := escapes (ih.2 (by omega))
      rw [Option.bind_some,g]
      exact ⟨fun e => (u.2.1 e).elim,fun _ => u⟩

theorem view_run (t : ℕ) :
    run table (blank s) t=(iterate table (vacant s) t).map view := by
  induction t with
  | zero => rw [←view_vacant]; rfl
  | succ t ih =>
    rw [run_add,ih]
    change _=((iterate _ _ t).bind (finiteStep _)).map view
    cases iterate table (vacant s) t with
    | none => rfl
    | some x =>
      change step table (view x)=(finiteStep table x).map view
      change (act _ x.s x.here).map _=((act _ x.s x.here).map (moveTape x)).map view
      cases act table x.s x.here with
      | none => rfl
      | some m => exact congrArg some (moveTape_view x m).symm

theorem miss (p q t : ℕ) (l r : Bits) :
    run table (blank s) t≠some (view (trial p (false::l) (field q r))) := by
  rw [view_run]
  intro h
  obtain ⟨x,g,e⟩ := Option.map_eq_some_iff.mp h
  have a := all s t
  rw [g] at a
  have u : (view x).2 1=false := a.1 (congrArg Prod.fst e)
  rw [e] at u
  contradiction


theorem noPair (p q t : ℕ) (big : 2≤p) (l r : Bits) :
    run table (blank s) t≠some (view (pair p q l r)) := by
  intro h
  apply miss s p q (t+startCost p) l (false::r)
  rw [run_add,h]
  exact iterate_sound (launch big l (field q (false::r)))

end TM17.Relay.Blank
#print axioms TM17.Relay.Blank.all
#print axioms TM17.Relay.Blank.noPair
