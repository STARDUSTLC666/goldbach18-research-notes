import Ray42
import Strips42
/-! Uniform subprogressions on which a finite family of first-order
additive formulas fails, even with arbitrary advice selecting the formula
separately at each row and arbitrary choice of intermediate section. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace New18.Room.Flow42
open FirstOrder Language Language.presburger
variable {I : Fence} {J E : Label} {k : ℕ} {A : Set ℕ} {α : Type*}

/-- Exact agreement only on one finite row of the grid. -/
def Agree (J E : Label) (k : ℕ) := ∀ u v, u+v=k → (J u v ↔ E u v)

lemma agrees_cut (h : Stable I) (g : Between I J) (a : 0<k)
    (t : top I k) (f : ∃ i j, i+j=k ∧ ¬J i j) (u : Agree J E k) : fits (cut E) (k+1) := by
  constructor
  · by_contra! z
    have w := downstream (J:=E) (k:=k) z
    have p := (u k 0 rfl).mp (g.start t a)
    obtain ⟨i,j,r,o⟩ := f
    exact o ((u i j r).mpr (w.all p i j r))
  intro x c y i
  obtain ⟨b,d,v,r⟩ := c
  rw [wt] at y
  have m : x∈cut J :=
    ⟨b,d,(u _ _ (by omega)).mpr v,fun s => r ((u _ _ (by omega)).mp s)⟩
  have e := cut_free h g m
  fin_cases i
  · exact e.1
  exact e.2

theorem prune_menu (F : α → Label) (l : ∀ i, IsSemilinearSet (grid (F i)))
    (a d : ℕ) (hd : 0<d) (T : Finset α) :
    ∃ b e : ℕ, 0<e ∧ ray b e ⊆ ray a d ∧ ∀ k∈ray b e, ∀ i∈T, ¬fits (cut (F i)) k := by
  classical
  induction T using Finset.induction_on with
  | empty => exact ⟨a,d,hd,Set.Subset.refl _,by simp⟩
  | @insert i T _ ih =>
    obtain ⟨b,e,p,v,w⟩ := ih
    obtain ⟨c,f,q,u,r⟩ := prune_ray (semi_cut (l i)) b e p
    refine ⟨c,f,q,u.trans v,?_⟩
    intro k m j n
    rcases Finset.mem_insert.mp n with h|o
    · rw [h]
      exact r _ m
    exact w k (u m) j o

/-- The progression depends only on the finite menu and the initial
progression. It is uniform over all step-closed predicates. -/
theorem uniform_failure [Finite α] (F : α → Label)
    (l : ∀ i, A.Definable presburger (grid (F i)))
    (a d : ℕ) (hd : 0<d) :
    ∃ b e : ℕ, 0<b ∧ 0<e ∧ ray b e ⊆ ray a d ∧
      ∀ k∈ray b e, ∀ (I : Fence) (J : Label), Stable I → Between I J →
        top I k → (∃ i j, i+j=k ∧ ¬J i j) → ∀ i, ¬Agree J (F i) k := by
  let _ := Fintype.ofFinite α
  obtain ⟨u,e,p,v,w⟩ := prune_menu F
    (fun i => definable_iff_isSemilinearSet.mp (l i)) (a+1) d hd Finset.univ
  obtain ⟨j,r⟩ := v (show u∈ray u e from ⟨0,by simp⟩)
  have pos : 0<u := by omega
  have sub (k : ℕ) (m : k∈ray (u-1+e) e) : k+1∈ray u e ∧ 0<k := by
    obtain ⟨n,rfl⟩ := m
    exact ⟨⟨n+1,by rw [Nat.succ_mul];omega⟩,by omega⟩
  refine ⟨u-1+e,e,by omega,p,?_,?_⟩
  · intro k m
    obtain ⟨n,y⟩ := v (sub _ m).1
    exact ⟨n,by omega⟩
  intro k m I J h g t f i c
  exact w _ (sub _ m).1 _ (Finset.mem_univ i) (agrees_cut h g (sub _ m).2 t f c)

/-- An arbitrary selector, even an uncomputable one, cannot represent
a safe invariant, even eventually. The chosen section can vary as well. -/
theorem no_menu [Finite α] (F : α → Label)
    (l : ∀ i, A.Definable presburger (grid (F i)))
    (h : Stable I) (s : Start I) (f : Safe I) (a d : ℕ) (hd : 0<d) :
    ∃ b e : ℕ, 0<e ∧ ray b e ⊆ ray a d ∧
      ∀ k∈ray b e, ∀ J, Between I J → ∀ i, ¬Agree J (F i) k := by
  obtain ⟨b,e,u,v,w,r⟩ := uniform_failure F l a d hd
  refine ⟨b,e,v,w,?_⟩
  intro k m J g
  have p : 0<k := by obtain ⟨_,rfl⟩ := m;omega
  have t := all_past h (h.home s) (by decide) (by decide) (by decide) (fun i _ => f i) k p
  exact r k m I J h g t ⟨0,k,by omega,fun y => f k (g.stop y p)⟩

end New18.Room.Flow42
#print axioms New18.Room.Flow42.agrees_cut
#print axioms New18.Room.Flow42.prune_menu
#print axioms New18.Room.Flow42.uniform_failure
#print axioms New18.Room.Flow42.no_menu
