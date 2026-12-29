import SpoolSpec
/-! From state zero, any tape containing at most one mark runs forever. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 5000
namespace TM17.Spool

theorem blankPath (t : ℕ) :
    Go table t (vacant 0) (L 0 [] (one t [])) := by
  induction t with
  | zero => rfl
  | succ t ih => exact ih.plus (show Go table 1 (L 0 [] (one t [])) (L 0 [] (one (t+1) [])) from rfl)

theorem noLeft (x : ℤ → Bool) (empty : ∀ i, i≤0 → x i=false) (t : ℕ) :
    ¬HaltAt (0,x) t := by
  suffices live : ∀ t : ℕ, ∀ y : ℤ → Bool, (∀ i, i≤0 → y i=false) →
      ∃ c, run table (0,y) t=some c by
    intro h
    obtain ⟨c,v⟩ := live (t+1) x empty
    rw [tooLate h (by omega)] at v
    contradiction
  intro u
  induction u with
  | zero => exact fun y _ => ⟨(0,y),rfl⟩
  | succ u ih =>
    intro y hy
    let z : ℤ → Bool := fun i => if i+(-1)=0 then true else y (i+(-1))
    have pos : ∀ i, i≤0 → z i=false := by
      intro i hi
      unfold z
      rw [ite_eq_right (by omega)]
      exact hy _ (by omega)
    have a : run table (0,y) 1=some (0,z) := by
      change step table (0,y)=_
      unfold step
      simp only [hy 0 (by decide)]
      rfl
    rw [Nat.add_comm,run_add,a]
    exact ih z pos

def single (d : ℕ) : Config 17 := (0,fun i => decide (i=-(d:ℤ)))

theorem viewSingle (d : ℕ) :
    view (blankLeft d [] [])=single d := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [single,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    cases d with
    | zero =>
      change (zero 1 [])[j]?.getD false=true ↔ _
      simp [read_rep]
    | succ k =>
      change (rep false k (rep true 1 (zero 1 [])))[j]?.getD false=true ↔ _
      simp [read_rep]
      omega
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero =>
      cases d with
      | zero => exact iff_of_true rfl (by omega)
      | succ d => exact iff_of_false (show ¬(false=true) by decide) (by omega)
    | succ j =>
      have e : (view (blankLeft d [] [])).2 (↑(j+1):ℤ)=false := allZero_nil j
      rw [e]
      exact iff_of_false (by decide) (by omega)

theorem waitRight (s : Fin 17) (a : act table s false=some (false,true,s))
    (k : ℕ) (l : Bits) :
    Go table k (R s l []) (R s (zero k l) []) := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have b : Go table 1 (R s (zero k l) []) (R s (zero (k+1) l) []) := by
      change (act table s false).map (moveTape _)=_
      rw [a];rfl
    exact ih.plus b

theorem singleLive (d t : ℕ) :
    ¬HaltAt (single d) t := by
  have h := loadLeft d [] []
  have g : Go table 2 (R 7 (one (d+1) [false]) [])
      (R 13 (one (d+3) [false]) []) := rfl
  have trace := (h.plus g).plus (waitRight 13 rfl (t+1) (one (d+3) [false]))
  have a := iterate_sound trace
  rw [viewSingle] at a
  intro stop
  rw [tooLate stop (by omega)] at a
  contradiction

theorem twoNeeded (x : ℤ → Bool) (small : ∀ i j, x i=true → x j=true → i=j)
    (t : ℕ) : ¬HaltAt (0,x) t := by
  by_cases has : ∃ i, i≤0 ∧ x i=true
  · obtain ⟨i,le,h⟩ := has
    have eq : (0,x)=single i.natAbs := by
      refine Prod.ext rfl ?_
      funext j
      apply Bool.eq_iff_iff.mpr
      simp only [single,decide_eq_true_eq]
      exact ⟨fun a => by have := small j i a h;omega,fun a => by rwa [show j=i by omega]⟩
    rw [eq]
    exact singleLive i.natAbs t
  apply noLeft x _ t
  intro i hi
  cases h : x i
  · rfl
  exact (has ⟨i,hi,h⟩).elim

theorem twoSuffice :
    ∃ x : ℤ → Bool, (∀ i, x i=true ↔ i= -20 ∨ i=2) ∧ HaltAt (0,x) 38308 := by
  refine ⟨(seed 23).2,?_,(oddTest _).mpr rfl⟩
  intro i
  simp only [seed,decide_eq_true_eq]
  omega

end TM17.Spool
#print axioms TM17.Spool.blankPath
#print axioms TM17.Spool.twoNeeded
#print axioms TM17.Spool.twoSuffice
