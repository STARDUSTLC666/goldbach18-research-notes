import CountList
/-! Relabel I as 0 and measure actual times of genuine halting. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Three

def HaltAt {d : ℕ} (m : Machine d) (x : Config d) (t : ℕ) :=
  ∃ z, run m x t=some z ∧ step m z=none

theorem haltStep {d : ℕ} (m : Machine d) (x : Config d) (t : ℕ) :
    HaltAt m x t ↔ run m x t≠none ∧ run m x (t+1)=none := by
  rw [run_add]
  constructor
  · rintro ⟨z,g,e⟩
    rw [g]
    exact ⟨by simp,e⟩
  rintro ⟨ok,dead⟩
  cases e : run m x t with
  | none => contradiction
  | some z => rw [e] at dead;exact ⟨z,e,dead⟩

theorem haltExists {d : ℕ} (m : Machine d) (x : Config d) :
    (∃ t, HaltAt m x t) ↔ ∃ t, run m x t=none := by
  constructor
  · rintro ⟨t,h⟩
    exact ⟨t+1,((haltStep m x t).mp h).2⟩
  rintro ⟨t,h⟩
  induction t with
  | zero => contradiction
  | succ i ih =>
    by_cases f : run m x i=none
    · exact ih f
    exact ⟨i,(haltStep m x i).mpr ⟨f,h⟩⟩

def swap (s : Fin 16) := if s=0 then (8:Fin 16) else if s=8 then 0 else s
theorem undo : ∀ s, swap (swap s)=s := by decide

section Relabel
variable {d : ℕ} (f : Fin 16 → Fin d) (g : Fin d → Fin 16)

def change (a : Move 16) : Move d := (a.1,a.2.1,f a.2.2)
def lift (x : Config 16) : Config d := (f x.1,x.2)
def image : Machine d := fun s =>
  ((table (g s)).1.map (change f),(table (g s)).2.map (change f))

variable (undoing : ∀ i, g (f i)=i)
include undoing

theorem liftStep (x : Config 16) :
    step (image f g) (lift f x)=(step table x).map (lift f) := by
  unfold step image lift
  simp only [undoing]
  cases x.2 0
  · simp only [Bool.false_eq_true,ite_false]
    cases (table x.1).1 <;> rfl
  · simp only [ite_true]
    cases (table x.1).2 <;> rfl

theorem liftRun (x : Config 16) (t : ℕ) :
    run (image f g) (lift f x) t=(run table x t).map (lift f) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add table,ih]
    cases run table x t with
    | none => rfl
    | some y => exact liftStep f g undoing y

theorem liftHalt (x : Config 16) (t : ℕ) :
    HaltAt (image f g) (lift f x) t ↔ HaltAt table x t := by
  rw [haltStep,haltStep,liftRun f g undoing,liftRun f g undoing,
    Option.map_eq_none_iff]
  simp only [ne_eq,Option.map_eq_none_iff]

end Relabel

def normalized : Machine 16 := image swap swap

namespace Count
variable {n c t t₄ t₆ : ℕ}

def source (n c : ℕ) := view (start [] (frame n (gap c [])))
def initial (n c : ℕ) : Config 16 := (0,(source n c).2)
def At (n c t : ℕ) := HaltAt normalized (initial n c) t

theorem geometry (n c : ℕ) (i : ℤ) :
    (initial n c).2 i=true ↔
      i= -1 ∨ i=0 ∨ i=(n:ℤ)+1 ∨ i=(n:ℤ)+4 ∨ i=(n:ℤ)+c+6 := by
  have z (j : ℕ) : ([]:Bits)[j]?.getD false=false := by simp
  cases i with
  | negSucc j =>
    cases j with
    | zero => exact iff_of_true rfl (Or.inl rfl)
    | succ j =>
      change ([]:Bits)[j]?.getD false=true ↔ _
      rw [z]
      exact iff_of_false (by decide) (by omega)
  | ofNat j =>
    rw [show Int.ofNat j=(j:ℤ) from rfl]
    cases j with
    | zero => exact iff_of_true rfl (by omega)
    | succ j =>
      change (rep false n (rep true 1 (rep false 2 (rep true 1
        (rep false (c+1) (rep true 1 []))))))[j]?.getD false=true ↔ _
      simp only [read_rep,z,Bool.false_eq_true,and_true,and_false,or_false,false_or]
      omega

theorem exactTime (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime) :
    At n c t ↔ t=duration n c := by
  change HaltAt (image swap swap) (lift swap (source n c)) t ↔ _
  rw [liftHalt swap swap undo,haltStep]
  have seen (u : ℕ) : run table (source n c) u=none ↔ duration n c<u :=
    afterStop (iterate_sound (finish hn hc bad [] [])) (undefined _ _ _)
  rw [ne_eq,seen,seen]
  omega

theorem existsTime (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime) : ∃! t, At n c t := by
  exact ⟨duration n c,(exactTime hn hc bad).mpr rfl,
    fun _ h => (exactTime hn hc bad).mp h⟩

theorem small : extra 4=44 ∧ extra 6=94 := by decide

theorem twoClocks (hn : 4≤n) (a : At n 4 t₄) (b : At n 6 t₆) :
    t₆=t₄+50*count n := by
  rw [(exactTime hn (by decide : 2≤4) (by decide)).mp a,
    (exactTime hn (by decide : 2≤6) (by decide)).mp b]
  unfold duration
  rw [small.1,small.2]
  omega

theorem countFromTimes (hn : 4≤n) (a : At n 4 t₄) (b : At n 6 t₆) :
    (t₆-t₄)/50=(pairs n).length := by
  have eq := twoClocks hn a b
  unfold count at eq
  omega

theorem equalClocks (hn : 4≤n) (a : At n 4 t₄) (b : At n 6 t₆) :
    t₄=t₆ ↔ ¬Has n := by
  have eq := twoClocks hn a b
  rw [←positiveCount hn]
  omega

theorem strongCriterion :
    (∀ n : ℕ, 4≤n → Even n → Has n) ↔
      ∀ n : ℕ, 4≤n → Even n → ∀ x y, At n 4 x → At n 6 y → x<y := by
  constructor
  · intro g n h e x y a b
    have pos := (positiveCount h).mpr (g n h e)
    have eq := twoClocks h a b
    omega
  intro all n h e
  obtain ⟨x,a,_⟩ := existsTime h (by decide : 2≤4) (by decide)
  obtain ⟨y,b,_⟩ := existsTime h (by decide : 2≤6) (by decide)
  have eq := twoClocks h a b
  have lt := all n h e x y a b
  exact (positiveCount h).mp (by omega)

end Count
end TM17.Three
#print axioms TM17.Three.Count.geometry
#print axioms TM17.Three.Count.exactTime
#print axioms TM17.Three.Count.twoClocks
#print axioms TM17.Three.Count.countFromTimes
#print axioms TM17.Three.Count.equalClocks
#print axioms TM17.Three.Count.strongCriterion
