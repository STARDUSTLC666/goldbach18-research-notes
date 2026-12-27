import Lattice42
/-! A finite set of cuts forces complete downstream membership in each
sufficiently late row.  This argument does not assume a reached row. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace New18.Room.Flow42
open FirstOrder Language Language.presburger
variable {I : Fence} {J : Label} {A : Set ℕ} {m k p q : ℕ}

def Flood (J : Label) (k : ℕ) :=
  ∀ u v, u+v=k → J u v → ∀ n≤u, J (u-n) (v+n)

lemma downstream (no : ∀ x∈cut J, x 0+x 1≠k+1) : Flood J k := by
  intro u v e a n
  induction n generalizing u v with
  | zero => intro;simpa
  | succ n ih =>
    intro b
    have g : J (u-1) (v+1) := by
      by_contra y
      have c : ![u,v+1] ∈ cut J :=
        ⟨by change 1≤u;omega,by change 1≤v+1;omega,a,y⟩
      exact no _ c (show u+(v+1)=k+1 by omega)
    have w := ih (u-1) (v+1) (by omega) g (by omega)
    rwa [show u-1-n=u-(n+1) by omega,show v+1+n=v+(n+1) by omega] at w

theorem finite_downstream (f : (cut J).Finite) : ∃ m, ∀ k≥m, Flood J k := by
  obtain ⟨b,y⟩ := (f.image (fun x => x 0+x 1)).bddAbove
  refine ⟨b,fun _ e => downstream ?_⟩
  intro x a
  have w : x 0+x 1≤b := y ⟨x,a,rfl⟩
  omega

lemma Flood.all (w : Flood J k) (s : J k 0) (u v : ℕ) (e : u+v=k) : J u v := by
  have g := w k 0 (by omega) s v (by omega)
  rwa [show k-v=u by omega,zero_add] at g

lemma Between.start (g : Between I J) (s : top I k) (a : 0<k) : J k 0 :=
  g.left _ _ a s

lemma Between.stop (g : Between I J) (s : J 0 k) (a : 0<k) : edge I k := by
  have u := g.right _ _ (by omega) s
  rw [atO,zero_add] at u
  exact u

theorem eventual_edge (h : Stable I) (g : Between I J)
    (d : A.Definable presburger (grid J)) :
    ∃ m, ∀ u v, m≤u+v → J u v → edge I (u+v) := by
  obtain ⟨b,r⟩ := finite_downstream (finite_cut h g d)
  refine ⟨b+1,?_⟩
  intro u v a w
  have y := r (u+v) (by omega) u v rfl w u le_rfl
  rw [Nat.sub_self,Nat.add_comm v u] at y
  exact g.stop y (by omega)

theorem all_late (h : Stable I) (g : Between I J)
    (d : A.Definable presburger (grid J)) :
    ∃ m, ∀ k≥m, top I k → (∀ u v, u+v=k → J u v) ∧ edge I k := by
  obtain ⟨b,r⟩ := finite_downstream (finite_cut h g d)
  refine ⟨b+1,?_⟩
  intro k a s
  have w := (r k (by omega)).all (g.start s (by omega))
  exact ⟨w,g.stop (w _ _ (by omega)) (by omega)⟩

theorem all_past (h : Stable I) (e : block I k p q) (a : 1≤p)
    (b : 2≤q) (f : p+q=2*k+4) (safe : ∀ r≥k, ¬edge I r) :
    ∀ r>k, top I r := by
  intro r v
  induction r, v using Nat.le_induction with
  | base => exact (h.exit_row e a b f).resolve_left (safe k le_rfl)
  | succ i _ ih => exact (h.exit_row ih (by omega) (by omega) (by omega)).resolve_left (safe i (by omega))

theorem forced_edge (h : Stable I) (g : Between I J)
    (d : A.Definable presburger (grid J))
    (e : block I k p q) (a : 1≤p) (b : 2≤q) (f : p+q=2*k+4) :
    ∃ r≥k, edge I r := by
  obtain ⟨m,u⟩ := all_late h g d
  by_contra! no
  have w := all_past h e a b f no
  exact no (k+m+1) (by omega) (u _ (by omega) (w _ (by omega))).2

theorem unavoidable (h : Stable I) (g : Between I J)
    (d : A.Definable presburger (grid J)) (s : I 0 fullBlank) :
    ∃ a x, I a x ∧ Locked x := by
  obtain ⟨_,_,v⟩ := forced_edge h g d (h.home s) (by decide) (by decide) (by decide)
  exact h.lock v

end New18.Room.Flow42
#print axioms New18.Room.Flow42.eventual_edge
#print axioms New18.Room.Flow42.all_late
#print axioms New18.Room.Flow42.forced_edge
#print axioms New18.Room.Flow42.unavoidable
