import SeedRank60
/-! An effective bound for the initial zero-reading leftward chain,
including the unavailable halting state. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace Goldbach18.Seed60
open Twin33 Seed54 Cross49 Rise56 Seed59 Unit50
variable {k : ℕ} {M : Machine k} {o z : Fin k} {p q a b n t u : ℕ}
  {x y : Config k} {i j : ℤ}


variable {s d : Fin k} {w : Bool} {f : ℕ → Fin k}

lemma Good.active (h : Good M s) : act M s false≠none := by
  obtain ⟨n,y,v⟩ := h
  generalize eq : (1:ℤ)=r at v
  cases v with
  | atCell => omega
  | before _ e _ =>
    intro bad
    have b : Twin33.read M (blank s)=none := bad
    rw [b] at e
    contradiction

lemma Good.different (v : Valid M o z) (h : Good M s) : s≠z := by
  rintro rfl
  have stop : Twin33.read M (output s 0)=none := Option.map_eq_none_iff.mp (v.stops _)
  apply h.active
  simpa only [Twin33.read,output,show decide ((0:ℤ) = -1 ∨ (1 ≤ (0:ℤ) ∧ (0:ℤ) ≤ ↑(0:ℕ))) =
    false by decide] using stop

lemma left (e : act M s false=some (w,false,d)) : Jump M s d := by
  have a : Twin33.read M (blank s)=some (w,false,d) := e
  refine ⟨blank s,_,1,1-dir false,by omega,by decide,⟨rfl,fun _ _ => rfl⟩,
    .before (by decide) a (.done _ _),rfl,?_⟩
  intro i hi
  simp only [move,dir,Bool.false_eq_true,↓reduceIte,blank]
  split <;> first | omega | rfl

theorem entry (v : Valid M o z) (e : act M o true=some (w,false,d)) : Good M d := by
  have g : run M (ray o) 1=some (move (ray o) w (dir false) d) := by
    change step M (ray o)=_
    have a : Twin33.read M (ray o)=some (w,false,d) := e
    unfold step
    unfold Twin33.read act at a
    dsimp only
    rw [a]
    rfl
  refine blank_return v (.inl rfl) g ⟨rfl,?_⟩
  intro i hi
  simp only [move,dir,Bool.false_eq_true,↓reduceIte,ray,blank]
  split
  · omega
  exact decide_eq_false (by omega)

theorem chain_bound (v : Valid M o z) (first : Good M (f 0))
    (h : ∀ i, i < n → Jump M (f i) (f (i+1))) : n+2 ≤ k ∧ Good M (f n) := by
  have ok (i : ℕ) (l : i ≤ n) : Good M (f i) := by
    induction i with
    | zero => exact first
    | succ i ih => exact ((h i l).lt (ih (by omega))).1
  have drop := (no_chain first h).2
  let g : Option (Fin (n+1)) → Fin k := fun x => x.elim z (fun i => f i)
  have inj : Function.Injective g := by
    intro i j e
    cases i with
    | none =>
      cases j with
      | none => rfl
      | some j => exact ((ok j (by omega)).different v e.symm).elim
    | some i =>
      cases j with
      | none => exact ((ok i (by omega)).different v e).elim
      | some j =>
        have same : rank M (f i)=rank M (f j) := congrArg (rank M) e
        apply congrArg some
        apply Fin.ext
        rcases lt_trichotomy i.val j.val with lt|eq|gt
        · have := drop i j lt (by omega)
          omega
        · exact eq
        have := drop j i gt (by omega)
        omega
  have count := Fintype.card_le_of_injective _ inj
  simp at count
  exact ⟨by omega,ok n le_rfl⟩

theorem table (v : Valid M o z) (e : act M o true=some (w,false,f 0))
    (h : ∀ i, i < n → ∃ b, act M (f i) false=some (b,false,f (i+1))) :
    n+2 ≤ k ∧ act M (f n) false≠none ∧ f n≠z := by
  have jump (i : ℕ) (l : i < n) : Jump M (f i) (f (i+1)) := by
    obtain ⟨_,edge⟩ := h i l
    exact left edge
  obtain ⟨limit,good⟩ := chain_bound v (entry v e) jump
  exact ⟨limit,good.active,good.different v⟩

end Goldbach18.Seed60
#print axioms Goldbach18.Seed60.entry
#print axioms Goldbach18.Seed60.chain_bound
#print axioms Goldbach18.Seed60.table
