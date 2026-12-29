import BoundedProbe
/-! The simulation bound only controls whether the checker can give a
certificate. A positive certificate rules out first exits at every time. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000
namespace TM17.Probe

def Good (p m : Program) (r : ℕ) : Prop :=
  r=1 ∨ r=2 ∨ (3≤r ∧ p (r-3)=40 ∧ m (r-3)<40)
variable {m p : Program}

theorem walk_ok (o : Extends m p) {b : ℕ} (f : ℕ)
    {t : ℕ} {c v : C} (a k : ℕ) (h : Trial m b t c)
    (old : ∀ u, Trial m b u v → t<u) :
    Good p m (walk p b f c v a k) := by
  induction f generalizing t c v a k with
  | zero => exact Or.inr (Or.inl rfl)
  | succ f ih =>
    rw [walk]
    have hc : inside c = true := by cases t <;> simp only [Trial] at h <;> exact h.1
    simp only [hc,Bool.not_true,Bool.false_eq_true,↓reduceIte]
    cases t with
    | zero =>
      rw [Trial] at h
      rw [ite_eq_left h.2.1, ite_eq_left h.2.2]
      exact Or.inl rfl
    | succ t =>
      have ne : ¬ (c.q=v.q ∧ c.l=v.l ∧ c.r=v.r) := by
        rintro ⟨q,l,r⟩
        have e : c=v := by cases c; cases v; simp_all only
        subst v
        exact (Nat.lt_irrefl _) (old _ h)
      have orig := h
      rw [Trial] at h
      rw [ite_eq_right (Nat.ne_of_lt h.2.1), ite_eq_right ne]
      by_cases e : p (key c) = 40
      · rw [ite_eq_left e]
        apply Or.inr; apply Or.inr
        rw [Nat.add_sub_cancel_left]
        exact ⟨by omega,e,h.2.2.1⟩
      · rw [ite_eq_right e, ← o _ e]
        split
        · exact ih _ _ h.2.2.2 (fun u hu => (unique orig hu) ▸ Nat.lt_succ_self t)
        · exact ih _ _ h.2.2.2 (fun u hu => Nat.lt_trans (Nat.lt_succ_self t) (old u hu))

theorem probe_ok (o : Extends m p) {n b : ℕ} (h : Gives m n b) :
    Good p m (probe p n b) := by
  obtain ⟨t,ht⟩ := h
  apply walk_ok o _ _ _ ht
  intro u hu
  cases u <;> simp [Trial,inside] at hu

theorem issue_ok (o : Extends m p) (h : Three m) : Good p m (issue p) := by
  unfold issue
  dsimp only
  split
  · split
    · exact probe_ok o h.2.2
    · exact probe_ok o h.2.1
  · exact probe_ok o h.1

theorem put_ok (o : Extends m p) (i : ℕ) : Extends m (put p i (m i)) := by
  intro j
  by_cases eq : j=i
  · simp only [put,eq,↓reduceIte,implies_true]
  · simp only [put,eq,↓reduceIte]
    exact o j

theorem disprove (h : Three m) {d : ℕ} (o : Extends m p)
    (cert : closed d p = true) : False := by
  induction d generalizing p with
  | zero =>
    have e := issue_ok o h
    simp only [closed,beq_iff_eq] at cert
    unfold Good at e
    omega
  | succ d ih =>
    have e := issue_ok o h
    rw [closed] at cert
    unfold Good at e
    rw [ite_eq_right (by omega : issue p≠0)] at cert
    split at cert
    · contradiction
    rename_i ge
    have a := (List.all_eq_true.mp cert) (m (issue p-3))
      (List.mem_range.mpr (by omega))
    exact ih (put_ok o _) a

end TM17.Probe
#print axioms TM17.Probe.disprove
