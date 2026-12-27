import Strips42
/-! An infinite triangular pattern, with arbitrarily wide blocks. -/
set_option autoImplicit false
set_option maxHeartbeats 3700000
namespace New18.Room.Flow42
variable {I : Fence} {J : Label}

theorem ladder (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I) (w : ℕ) :
    ∃ a : ℕ → ℕ, StrictMono a ∧
      ∀ i j, j< i → ∀ x≤w, ∀ y≤w,
        J (a i+x) (a j+y) ∧ ¬J (a j+y) (a i+x) := by
  choose t b e using (fun r => rectangle h g s f (r+w) w)
  let a : ℕ → ℕ := Nat.rec 0 (fun _ r => t r)
  have m : StrictMono a := strictMono_nat_of_lt_succ (fun i => by
    have l := b (a i)
    exact show a i<t (a i) by omega)
  refine ⟨a,m,?_⟩
  intro i j l x p y q
  cases i with
  | zero => omega
  | succ i =>
    have r := m.monotone (show j≤ i by omega)
    have z : a j+y≤a i+w := by omega
    exact ⟨(e _).1 x p _ z,(e _).2 _ z x p⟩

theorem stairs (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I) (w : ℕ) :
    ∃ l r : ℕ → ℕ, StrictMono l ∧ StrictMono r ∧
      ∀ i j, ∀ x≤w, ∀ y≤w, (J (l i+x) (r j+y) ↔ j≤ i) := by
  obtain ⟨a,m,c⟩ := ladder h g s f w
  refine ⟨fun i => a (2*i+1),fun j => a (2*j),
    fun _ _ l => m (by omega),fun _ _ l => m (by omega),?_⟩
  intro i j x b y d
  constructor
  · intro z
    by_contra! e
    exact (c (2*j) (2*i+1) (by omega) y d x b).2 z
  intro e
  exact (c (2*i+1) (2*j) (by omega) x b y d).1

theorem no_left_summary (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I)
    {α : Type*} [Finite α] (code : ℕ → α) (accept : α → ℕ → Prop) :
    ¬∀ u v, J u v ↔ accept (code u) v := by
  intro e
  obtain ⟨l,r,_,_,v⟩ := stairs h g s f 0
  have inj : Function.Injective (fun i => code (l i)) := by
    intro i j y
    change code (l i)=code (l j) at y
    have c (k : ℕ) : (k≤ i ↔ k≤j) := by
      rw [←v i k 0 le_rfl 0 le_rfl,←v j k 0 le_rfl 0 le_rfl,e,e];simp only [Nat.add_zero,y]
    exact le_antisymm ((c i).mp le_rfl) ((c j).mpr le_rfl)
  exact (Finite.of_injective _ inj).false

theorem no_right_summary (h : Stable I) (g : Between I J) (s : Start I) (f : Safe I)
    {α : Type*} [Finite α] (code : ℕ → α) (accept : ℕ → α → Prop) :
    ¬∀ u v, J u v ↔ accept u (code v) := by
  intro e
  obtain ⟨l,r,_,_,v⟩ := stairs h g s f 0
  have inj : Function.Injective (fun j => code (r j)) := by
    intro i j y
    change code (r i)=code (r j) at y
    have c (k : ℕ) : (i≤k ↔ j≤k) := by
      rw [←v k i 0 le_rfl 0 le_rfl,←v k j 0 le_rfl 0 le_rfl,e,e];simp only [Nat.add_zero,y]
    exact le_antisymm ((c j).mpr le_rfl) ((c i).mp le_rfl)
  exact (Finite.of_injective _ inj).false

end New18.Room.Flow42
#print axioms New18.Room.Flow42.stairs
#print axioms New18.Room.Flow42.no_left_summary
#print axioms New18.Room.Flow42.no_right_summary
