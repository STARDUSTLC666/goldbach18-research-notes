import SignalTwin42
/-! The exact lower bound survives restriction to a single localized
edit: at most six changed cells in one interval of seven. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace New18.Room.Probe42
open Fork41 Head Rotor34
variable {x y : FullConf} {k m j : ℕ} {S : Finset ℕ}

def small (x y : FullConf) :=
  ∃ c b : ℕ, c≤b ∧ b≤c+6 ∧ ∀ j : ℕ, y.2 (-(j:ℤ))≠x.2 (-(j:ℤ)) →
    c≤j ∧ j≤c+6 ∧ j≠b

def restricted (x : FullConf) (S : Finset ℕ) :=
  ∀ y, alike x y S → small x y → ∀ m : ℕ, 0<m → ¬Word y m

lemma unchanged (x : FullConf) : small x x :=
  ⟨1,1,le_rfl,by decide,fun _ d => (d rfl).elim⟩

lemma narrow (h : corridor k x) (l : m≤k+7) : small x (carve x m) := by
  by_cases r : m≤k+4
  · refine ⟨m,m+6,by omega,le_rfl,?_⟩
    intro j f
    rw [Ne,Bool.eq_iff_iff,carved,h.2] at f
    omega
  refine ⟨k+4,m,by omega,by omega,?_⟩
  intro j f
  rw [Ne,Bool.eq_iff_iff,carved,h.2] at f
  omega

private lemma copies (g : Word y m) (x : FullConf) (l : j≤m+5) :
    (carve x m).2 (-(j:ℤ))=y.2 (-(j:ℤ)) := by
  apply Bool.eq_iff_iff.mpr
  rw [carved]
  by_cases h : j<m
  · exact iff_of_true (.inl h) (word_ones g h)
  obtain ⟨a,b,c,d,e,f⟩ := cut g
  rcases (show j=m ∨ j=m+1 ∨ j=m+2 ∨ j=m+3 ∨ j=m+4 ∨ j=m+5 by omega)
    with rfl|rfl|rfl|rfl|rfl|rfl
  · rw [a];simp
  · rw [b];exact iff_of_true (.inr (.inl ⟨by omega,by omega⟩)) rfl
  · rw [c];exact iff_of_true (.inr (.inl ⟨by omega,by omega⟩)) rfl
  · rw [d];exact iff_of_true (.inr (.inl ⟨by omega,by omega⟩)) rfl
  · rw [e];simp
  · rw [f];simp

theorem local_iff (h : corridor k x) : restricted x S ↔ certificate x S := by
  constructor
  · intro a y e m p g
    by_cases l : m≤k+7
    · apply a (carve x m) ⟨rfl,other_side h p,?_⟩ (narrow h l) m p (forced h.1)
      intro j u
      by_cases q : j≤m+5
      · exact (copies g x q).trans (e.2.2 j u)
      apply Bool.eq_iff_iff.mpr
      rw [carved,h.2];omega
    apply a (carve x (k+4)) ⟨rfl,other_side h (by omega),?_⟩ (narrow h (by omega))
      (k+4) (by omega) (forced h.1)
    intro j u
    have r : j<m → j≤k+3 := by
      intro b
      exact (h.2 j).mp ((e.2.2 j u).symm.trans (word_ones g b))
    apply Bool.eq_iff_iff.mpr
    rw [carved,h.2]
    omega
  exact fun a y g _ => a y g

theorem localized_budget (h : corridor k x) (p : 8≤k) :
    restricted x (sample k) ∧ (sample k).card=(k+2)/3+3 ∧
      ∀ S, restricted x S → k ∈ S ∧ (sample k).card ≤ S.card := by
  obtain ⟨c,s,_⟩ := exact_budget h p
  refine ⟨(local_iff h).mpr c,s,?_⟩
  intro S b
  rw [s]
  exact necessity h p ((local_iff h).mp b)

/-- A lower bound on positive reachability certificates at actual visited
configurations. Only finite modifications are quantified. -/
theorem reachable_cost (g : Good k) (p : 8≤k) :
    ∃ t, pos t=2*(k:ℤ)+3 ∧ ∀ S,
      (∀ y, alike (run fullStep fullBlank t) y S →
       small (run fullStep fullBlank t) y → Reach y) →
      k ∈ S ∧ (k+2)/3+3 ≤ S.card := by
  obtain ⟨t,d,h,b⟩ := enters g (by omega)
  refine ⟨t,d,?_⟩
  intro S a
  apply necessity h p
  apply (local_iff h).mp
  intro y u l m v
  have e : gap k y := by
    rw [gap,u.2.1 _ (by omega),u.2.1 _ (by omega)]
    exact b
  exact incompatible e (by omega) (a y u l) m v
end New18.Room.Probe42
#print axioms New18.Room.Probe42.local_iff
#print axioms New18.Room.Probe42.localized_budget
#print axioms New18.Room.Probe42.reachable_cost
