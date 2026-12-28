import FlowPath60
set_option autoImplicit false
set_option maxHeartbeats 4200000
namespace New18.Room.Flow60
open Head Rotor34 Flow41 Orbit31
open Flow54 (beginning)
variable {i j k t u a b n r s p q : ℕ}

def Pin (t : ℕ) := ¬ Local.Away (run step blank t)
lemma lift_next (g : Reached a (pair p q) k) (e : p+q=2*k+4) (l : 2≤p) (r : 2≤q)
    (f : run step (pair p q) n=pair (next p q).1 (next p q).2) :
    ∃ j : ℕ, Reached (a+n) (pair (next p q).1 (next p q).2) j ∧
      (next p q).1+(next p q).2=2*j+4 := by
  have y : run step blank (a+n)=pair (next p q).1 (next p q).2 := by rw [run_add,g.config,f]
  unfold Flow41.next at *
  by_cases h : Flow40.tests p q
  · rw [ite_eq_left h] at y ⊢
    obtain ⟨u,_,v⟩ := Rotor34.rise l r h.1 h.2
    have w := g.follow v.box
    have z := w.config
    rw [le_antisymm (Raw45.order y z) (Raw45.order z y)]
    exact ⟨k+1,by simpa using w,by simp;omega⟩
  rw [ite_eq_right h] at y ⊢
  obtain ⟨u,_,v⟩ := Rotor34.drop l r h
  have w := g.follow v
  have z := w.config
  rw [le_antisymm (Raw45.order y z) (Raw45.order z y)]
  exact ⟨k,by simpa using w,by simp;omega⟩

lemma track (g : Reached a (pair p q) k) (e : p+q=2*k+4) (l : 1≤p) (r : 2≤q)
    (h : Pin (a+t)) :
    ∃ j p q : ℕ, Reached (a+t) (pair p q) j ∧ p+q=2*j+4 ∧ 1≤p ∧ 2≤q := by
  induction t using Nat.strong_induction_on generalizing p q a k with
  | ind t ih =>
    by_cases z : t=0
    · subst t;exact ⟨k,p,q,g,e,l,r⟩
    have b : 2≤p := by
      by_contra! u
      rw [show p=1 by omega] at g
      exact after_unit_not_O g.config (show a<a+t by omega) (by
        by_contra f
        exact h (.inl f))
    obtain ⟨n,d,y,c⟩ := Local.next_pair b r
    have m : n≤t := by
      by_contra! u
      rw [Pin,run_add,g.config] at h
      exact h (c t (by omega) u)
    obtain ⟨j,w,v⟩ := lift_next g e b r y
    rw [show a+t=a+n+(t-n) by omega] at h ⊢
    exact ih _ (by omega : t-n<t) w v (by unfold Flow41.next;split <;> simp <;> omega)
      (by unfold Flow41.next;split <;> simp; omega) h

theorem source (h : Pin t) :
    ∃ j p q : ℕ, Reached t (pair p q) j ∧ p+q=2*j+4 ∧ 1≤p ∧ 2≤q := by
  have u : 26≤t := by
    by_contra! v
    have b : ∀ i : Fin 26, Local.Away (run step blank i.val) := by
      unfold Local.Away
      decide +kernel
    exact h (b ⟨t,v⟩)
  rw [show t=26+(t-26) by omega] at h ⊢
  exact track (beginning (i:=0) (by intro j l;omega)) rfl (by decide) (by decide) h

end New18.Room.Flow60
#print axioms New18.Room.Flow60.source
