import ShiftSlots
/-! A sharp horizon for all 34 reads and for identifying all writes,
directions and next states. The direction test adapts WeaveRigid. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 6000
namespace TM17.Shift.Slots
open Cut

def Covered (f : Bool) (t : ℕ) :=
  ∀ s b, ∃ i≤t, Reading (source f) s b i

theorem covered (f : Bool) (t : ℕ) : Covered f t ↔ last f≤t := by
  constructor
  · intro all
    obtain ⟨i,le,g⟩ := all 4 false
    by_contra small
    exact (firstE f).1 i (by omega) g
  intro le s b
  obtain ⟨⟨_,x,g,a,c,_⟩,bd⟩ := earliest f s b
  exact ⟨_,bd.trans le,x,g,a,c⟩

theorem allButE (f : Bool) (t : ℕ) :
    (∀ s b, ¬(s=4 ∧ b=false) → ∃ i≤t, Reading (source f) s b i) ↔ first33 f≤t := by
  constructor
  · intro all
    have key : ∃ s b, ¬(s=4 ∧ b=false) ∧ (sample f s b).1=first33 f := by
      cases f
      · exact ⟨13,false,by decide,rfl⟩
      · exact ⟨15,false,by decide,rfl⟩
    obtain ⟨s,b,ne,eq⟩ := key
    obtain ⟨i,le,g⟩ := all s b ne
    by_contra small
    exact (earliest f s b).1.1 i (by omega) g
  intro le s b ne
  obtain ⟨⟨_,x,g,a,c,_⟩,_⟩ := earliest f s b
  have bd : ∀ (j : Bool) s b, ¬(s=4 ∧ b=false) → (sample j s b).1≤first33 j :=
    by decide +kernel
  exact ⟨_,(bd f s b ne).trans le,x,g,a,c⟩

def Through (m : Machine 17) (f : Bool) (t : ℕ) :=
  ∀ i≤t, run m (source f) i=run table (source f) i

def erase (s : Fin 17) (b : Bool) : Machine 17 := fun q =>
  if q=s then if b then ((table s).1,none) else (none,(table s).2) else table q

theorem deletion (f : Bool) (s : Fin 17) (b : Bool) :
    Through (erase s b) f (sample f s b).1 ∧
    run (erase s b) (source f) ((sample f s b).1+1)=none := by
  obtain ⟨⟨before,c,g,st,bit,_⟩,_⟩ := earliest f s b
  have h : Through (erase s b) f (sample f s b).1 := by
    intro i le
    induction i with
    | zero => rfl
    | succ i ih =>
      rw [run_add, run_add table,ih (by omega)]
      cases e : run table (source f) i with
      | none => rfl
      | some x =>
        have skip : ¬ (x.1=s ∧ x.2 0=b) :=
          fun h => before i le ⟨x,e,h.1,h.2⟩
        change step (erase s b) x=step table x
        unfold step erase
        by_cases a : x.1=s
        · have d : x.2 0≠b := fun h => skip ⟨a,h⟩
          rw [a,ite_eq_left rfl]
          cases b <;> cases k : x.2 0 <;> first | rfl | exact (d k).elim
        · rw [ite_eq_right a]
  refine ⟨h,?_⟩
  rw [run_add,h _ le_rfl,g]
  change step (erase s b) c=none
  cases b <;> simp [step,erase,st,bit]

def update (c : Config 17) (m : Move 17) : Config 17 :=
  (m.2.2,fun i : ℤ => let j := i+(if m.2.1 then 1 else -1)
                       if j=0 then m.1 else c.2 j)

theorem visible {c : Config 17} {u v : Move 17} {j : ℤ}
    (a : j+1≠0) (b : j+(-1)≠0) (ne : c.2 (j+1)≠c.2 (j+(-1)))
    (h : update c u=update c v) : u=v := by
  obtain ⟨i,d,s⟩ := u
  obtain ⟨k,e,t⟩ := v
  have st : s=t := congrArg Prod.fst h
  subst t
  have eq (r : ℤ) := congrArg (fun x : Config 17 => x.2 r) h
  have dir : d=e := by
    have y := eq j
    cases d <;> cases e <;> simp [update,a,b] at y ⊢
    · exact ne y.symm
    · exact ne y
  subst e
  have value : i=k := by
    cases d
    · exact eq 1
    · exact eq (-1)
  rw [value]


theorem determined (f : Bool) (m : Machine 17) (s : Fin 17) (b : Bool)
    (h : Through m f ((sample f s b).1+1)) : act m s b=act table s b := by
  obtain ⟨⟨_,x,g,st,bit,pos,neg,ne⟩,_⟩ := earliest f s b
  have u := h _ le_rfl
  rw [run_add, run_add table, h _ (Nat.le_succ _),g] at u
  change (act m x.1 (x.2 0)).map (update x) =
    (act table x.1 (x.2 0)).map (update x) at u
  rw [st,bit] at u
  revert u
  cases act m s b <;> cases act table s b <;> simp
  exact visible pos neg ne

theorem rigid (f : Bool) (t : ℕ) :
    (∀ m, Through m f t → m=table) ↔ last f<t := by
  constructor
  · intro unique
    by_contra small
    have eq := unique silent (fun i (le : i≤t) => same f i (by omega))
    have : act silent 4 false=act table 4 false :=
      congrArg (fun m => act m 4 false) eq
    contradiction
  intro big m path
  have all (s : Fin 17) (b : Bool) : act m s b=act table s b := by
    have le := (earliest f s b).2
    exact determined f m s b (fun i hi => path i (by omega))
  funext s
  exact Prod.ext (all s false) (all s true)

end TM17.Shift.Slots
#print axioms TM17.Shift.Slots.covered
#print axioms TM17.Shift.Slots.deletion
#print axioms TM17.Shift.Slots.rigid
