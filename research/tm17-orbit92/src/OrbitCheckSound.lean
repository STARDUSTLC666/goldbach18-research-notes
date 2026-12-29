import OrbitCheck
/-! A branch can be eliminated by reaching a wrong first B0, verifying
an infinite one-sided trajectory or revisiting a configuration. Inconclusive paths
are recorded with code 2 and cannot support a certificate. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 12000
namespace TM17.OrbitCheck
variable {p : Plan} {m : Machine 17} {n t v : ℕ} {x y : Cell}

theorem unique (h : Legal m n t x) (g : Legal m n v x) : t=v := by
  induction t generalizing x v with
  | zero =>
    cases v with
    | zero => rfl
    | succ v => simp only [Legal] at h g; exact (g.1 h.1).elim
  | succ t ih =>
    cases v with
    | zero => simp only [Legal] at h g; exact (h.1 g.1).elim
    | succ v =>
      simp only [Legal] at h g
      obtain ⟨_,u,m1,l⟩ := h
      obtain ⟨_,z,m2,r⟩ := g
      rw [m1] at m2
      cases m2
      exact congrArg Nat.succ (ih l r)

theorem complete_fill (o : Completes m p) {u : Action}
    (h : act m x.s x.here=some u) : Completes m (fill p (pos x) u) := by
  intro s b w e
  unfold fill at e
  by_cases f : 2*s.val+(if b then 1 else 0)=pos x
  · rw [ite_eq_left f] at e
    unfold pos at f
    have a : s=x.s := Fin.ext (by split_ifs at f <;> omega)
    have d : b=x.here := by cases b <;> cases c : x.here <;> simp [c] at f <;> first | rfl | omega
    subst s
    subst b
    cases e
    exact h
  · rw [ite_eq_right f] at e
    exact o _ _ _ e

def Good (m : Machine 17) (p : Plan) (r : ℕ) :=
  r=1 ∨ r=2 ∨ (3≤r ∧ ∃ u, Completes m (fill p (r-3) u))

theorem path (o : Completes m p) (f : ℕ) (a k : ℕ)
    (h : Legal m n t x) (old : k≠0 → ∀ v, Legal m n v y → t<v) :
    Good m p (check p n f x y a k) := by
  induction f generalizing a k t x y with
  | zero => exact Or.inr (Or.inl rfl)
  | succ f ih =>
    rw [check]
    cases t with
    | zero =>
      rw [Legal] at h
      rw [ite_eq_left h.1, ite_eq_left h.2]
      exact Or.inl rfl
    | succ t =>
      have ne : ¬(x=y ∧ k≠0) := by
        rintro ⟨rfl,hk⟩
        exact (Nat.lt_irrefl _) (old hk _ h)
      have orig := h
      rw [Legal] at h
      obtain ⟨no,u,inst,tail⟩ := h
      rw [ite_eq_right no,ite_eq_right ne]
      cases e : p x.s x.here with
      | none =>
        dsimp only
        right;right
        exact ⟨by omega,u,by rw [Nat.add_sub_cancel_left]; exact complete_fill o inst⟩
      | some z =>
        dsimp only
        have same := o _ _ _ e
        rw [inst] at same
        cases same
        split
        · exact ih _ _ tail (fun _ v hv => (unique orig hv) ▸ Nat.lt_succ_self t)
        · exact ih _ _ tail (fun hk v hv => Nat.lt_trans (Nat.lt_succ_self t) (old hk v hv))

theorem probe_ok (o : Completes m p) (h : ∃ t, Legal m n t x) :
    Good m p (probe p n x) := by
  obtain ⟨t,ht⟩ := h
  apply path o _ _ _ ht
  intro bad
  contradiction

theorem first_ok (o : Completes m p) (h : ∃ t, Legal m 5 t left9) :
    Good m p (firstProbe p) := by
  unfold firstProbe
  split
  · split
    · rename_i e
      obtain ⟨t,g⟩ := h
      exact (noHit o e (legalHit g)).elim
    · exact Or.inr (Or.inl rfl)
  · exact probe_ok o h

theorem ask_ok (o : Completes m p) (h : Handles m) : Good m p (ask p) := by
  unfold ask
  dsimp only
  split
  · exact probe_ok o h.2
  · exact first_ok o h.1

theorem exhaustive : ∀ u : Action, u ∈ answers := by
  rintro ⟨b,d,s⟩
  apply List.mem_flatMap.mpr
  refine ⟨s, ?_, ?_⟩
  · simp
  · cases b <;> cases d <;> simp

theorem disprove (h : Handles m) {d : ℕ} (o : Completes m p)
    (cert : closed d p=true) : False := by
  induction d generalizing p with
  | zero =>
    have e := ask_ok o h
    simp only [closed,beq_iff_eq] at cert
    unfold Good at e
    omega
  | succ d ih =>
    have e := ask_ok o h
    rw [closed] at cert
    unfold Good at e
    rw [ite_eq_right (by omega : ask p≠0)] at cert
    split at cert
    · contradiction
    rename_i ge
    obtain ⟨u,filled⟩ := (e.resolve_left (by omega) |>.resolve_left (by omega)).2
    exact ih filled (List.all_eq_true.mp cert u (exhaustive u))

def LocalEdit (m : Machine 17) :=
  ∀ s b, ¬((s=3 ∧ b=true) ∨ s=4) → act m s b=act Orbit.table s b

theorem extend (e : LocalEdit m) : Completes m core := by
  intro s b u h
  unfold core at h
  split at h
  · contradiction
  · rename_i ne
    exact (e s b ne).trans h

end TM17.OrbitCheck
#print axioms TM17.OrbitCheck.disprove
