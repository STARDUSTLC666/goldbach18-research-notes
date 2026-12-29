import JumpRow
/-! Blank starts of the 15 displayed tables. An outward self-loop
prevents them from ever reading the usual B entry. Any other choice
of the free action makes every transition defined. -/
set_option autoImplicit false
set_option maxHeartbeats 25000000
set_option maxRecDepth 10000
namespace TM17.Jump.Blank
open Turn (point)
variable (j : Variant) (s : Fin 17) {t : ℕ}

def drift (j : Variant) (x : Tape 17) :=
  x.here=false ∧ x.s≠1 ∧ ∃ b d : Bool, act (table j none) x.s false=some (b,d,x.s) ∧
    (if d then x.right else x.left)=[]
instance (x : Tape 17) : Decidable (drift j x) := by unfold drift; infer_instance

def good (j : Variant) (t : ℕ) (y : Option (Tape 17)) : Prop :=
  match y with
  | none => True
  | some x => (x.s=1 → x.right[0]?.getD false=false) ∧ (13≤t → drift j x)
instance (y : Option (Tape 17)) : Decidable (good j t y) := by
  cases y <;> unfold good <;> infer_instance

theorem finite : ∀ j : Variant, ∀ s : Fin 17, ∀ t : Fin 14,
    good j t.val (iterate (table j none) (vacant s) t.val) := by decide +kernel

theorem escapes {x : Tape 17} (h : drift j x) :
    ∃ y, finiteStep (table j none) x=some y ∧ drift j y := by
  obtain ⟨s,l,c,r⟩ := x
  obtain ⟨rfl,hs,b,d,a,h⟩ := h
  change (table j none s).1=some (b,d,s) at a
  cases d
  · change l=[] at h
    subst l
    refine ⟨⟨s,[],false,b::r⟩,?_,rfl,hs,b,false,a,rfl⟩
    change (table j none s).1.map _=_
    rw [a];rfl
  · change r=[] at h
    subst r
    refine ⟨⟨s,b::l,false,[]⟩,?_,rfl,hs,b,true,a,rfl⟩
    change (table j none s).1.map _=_
    rw [a];rfl

theorem all (t : ℕ) : good j t (iterate (table j none) (vacant s) t) := by
  induction t with
  | zero => exact finite j s 0
  | succ t ih =>
    by_cases small : t+1<14
    · exact finite j s ⟨t+1,small⟩
    change good j _ ((iterate (table j none) (vacant s) t).bind (finiteStep _))
    cases h : iterate (table j none) (vacant s) t with
    | none => exact True.intro
    | some x =>
      rw [h] at ih
      obtain ⟨y,g,u⟩ := escapes j (ih.2 (by omega))
      rw [Option.bind_some,g]
      exact ⟨fun e => (u.2.1 e).elim,fun _ => u⟩

theorem view_run (t : ℕ) :
    run (table j none) (blank s) t=(iterate (table j none) (vacant s) t).map view := by
  induction t with
  | zero => rw [←view_vacant]; rfl
  | succ t ih =>
    rw [run_add,ih]
    change _=((iterate _ _ t).bind (finiteStep _)).map view
    cases iterate (table j none) (vacant s) t with
    | none => rfl
    | some x =>
      change step (table j none) (view x)=(finiteStep (table j none) x).map view
      change (act _ x.s x.here).map _=((act _ x.s x.here).map (moveTape x)).map view
      cases act (table j none) x.s x.here with
      | none => rfl
      | some m => exact congrArg some (moveTape_view x m).symm

theorem miss (p q t : ℕ) (l r : Bits) :
    run (table j none) (blank s) t≠some (view (point p q l r)) := by
  rw [view_run]
  intro h
  obtain ⟨x,g,e⟩ := Option.map_eq_some_iff.mp h
  have a := all j s t
  rw [g] at a
  have u : (view x).2 1=false := a.1 (congrArg Prod.fst e)
  rw [e] at u
  contradiction

theorem noInput (n t : ℕ) (big : 6≤n) (l r : Bits) :
    run (table j none) (blank s) t≠some (view (input n l r)) := by
  intro h
  apply miss j s (n-3) 3 (t+home j (n-3)) l (false::r)
  rw [run_add,h]
  exact iterate_sound (start j none (p:=n-3) (by omega) 3 l r)

theorem full : ∀ j : Variant, ∀ s : Fin 17, ∀ b : Bool,
    (act (table j (some (false,false,0))) s b).isSome=true := by decide +kernel

theorem total (f : Move 17) (b : Bool) :
    (act (table j (some f)) s b).isSome=true := by
  have same : (act (table j (some f)) s b).isSome=
      (act (table j (some (false,false,0))) s b).isSome := by
    fin_cases s <;> cases b <;> first | rfl | change (outer j (some f)).isSome=(outer j (some (false,false,0))).isSome
    unfold outer;split <;> rfl
  exact same.trans (full j s b)

theorem noCombined (f : Free) (n : ℕ) (big : 6≤n) (l r : Bits) :
    ¬((∃ t, run (table j f) (blank s) t=some (view (input n l r))) ∧
       Halts (table j f) (blank s)) := by
  rintro ⟨⟨t,h⟩,u,x,_,d⟩
  cases f with
  | none => exact noInput j s n t big l r h
  | some a =>
    have e := total j x.1 a (x.2 0)
    change (act _ x.1 (x.2 0)).map _=none at d
    cases act (table j (some a)) x.1 (x.2 0) <;> simp_all

end TM17.Jump.Blank
#print axioms TM17.Jump.Blank.all
#print axioms TM17.Jump.Blank.miss
#print axioms TM17.Jump.Blank.noInput
#print axioms TM17.Jump.Blank.noCombined
