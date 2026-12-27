import Tape
/-! Reachability of the exact pair configurations on the blank orbit.
The intermediate exclusion is isolated as an explicit first-return hypothesis.
The converse uses only the already verified ordinary transition law. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 10000
namespace New18.Checkpoint

def Valid (p q : ℕ) : Prop :=
  1 ≤ p ∧ 2 ≤ q ∧ (p+q)%2=0 ∧
  (∀ k, k<p+q → k%2=0 → 4≤k → Represents k) ∧
  (∀ a b : ℕ, a.Prime → b.Prime → a+b=p+q → a≤p)

def First : Prop := ∀ p q : ℕ, 2 ≤ p → 2 ≤ q →
  ∃ t, 0<t ∧ run step (pair p q) t =
    (if p.Prime ∧ q.Prime then pair (p+q) 2 else pair (p-1) (q+1)) ∧
    ∀ i, 0< i → i<t → ∀ a b, run step (pair p q) i ≠ pair a b

variable {p q t a b : ℕ}

private def beforeZero : Tape → ℕ
  | true::xs => beforeZero xs + 1
  | _ => 0

private lemma readFirst (p q : ℕ) : beforeZero (pair p q).r = p := by
  induction p with
  | zero => rfl
  | succ p ih => exact congrArg Nat.succ ih

theorem injective (h : pair p q = pair a b) : p=a ∧ q=b := by
  have c := congrArg (fun x : Conf => beforeZero x.r) h
  change beforeZero (pair p q).r = beforeZero (pair a b).r at c
  rw [readFirst,readFirst] at c
  have l := congrArg (fun x : Conf => x.r.length) h
  change (pair p q).r.length = (pair a b).r.length at l
  rw [pair_right_length,pair_right_length] at l
  omega

/-- During boot every visit to O has a zero at the head. -/
theorem boot_exclusion (ht : t<26) (p q : ℕ) : run step blank t ≠ pair p q := by
  have scan : ∀ i : Fin 26, (run step blank i.val).s ≠ .O ∨
      (run step blank i.val).h = false := by decide +kernel
  have h : (run step blank t).s ≠ .O ∨ (run step blank t).h = false := scan ⟨t,ht⟩
  intro e
  rw [e] at h
  exact h.elim (fun n => n rfl) (fun x => by cases x)

theorem unit_exclusion (q : ℕ) (ht : 0<t) (a b : ℕ) :
    run step (pair 1 q) t ≠ pair a b := by
  cases t with
  | zero => omega
  | succ k =>
    rcases unit_tail q k with h|h <;> rw [h] <;> intro e <;> cases e

theorem initial : Valid 2 2 := by
  refine ⟨by decide,by decide,by decide,?_,?_⟩
  · intro n l _ z
    omega
  intro a b _ hb e
  have := hb.two_le
  omega

theorem merge (v : Valid p q) (h : p.Prime ∧ q.Prime) : Valid (p+q) 2 := by
  obtain ⟨l,r,ev,prev,_⟩ := v
  refine ⟨by omega,by decide,by omega,?_,?_⟩
  · intro k lt even lo
    by_cases e : k=p+q
    · exact ⟨p,q,h.1,h.2,e⟩
    exact prev k (by omega) even lo
  intro a b _ hb e
  have := hb.two_le
  omega

theorem decrement (v : Valid p q) (hp : 2≤p) (h : ¬(p.Prime ∧ q.Prime)) :
    Valid (p-1) (q+1) := by
  obtain ⟨_,r,ev,prev,cap⟩ := v
  refine ⟨by omega,by omega,by omega,fun k lt => prev k (by omega),?_⟩
  intro x y px py s
  have le := cap x y px py (by omega)
  by_contra bad
  exact h ⟨by rwa [show p=x by omega],by rwa [show q=y by omega]⟩

theorem follow (first : First) (v : Valid p q) (hit : run step (pair p q) t = pair a b) :
    Valid a b := by
  induction t using Nat.strong_induction_on generalizing p q with
  | ind t ih =>
    by_cases z : t=0
    · subst t
      obtain ⟨rfl,rfl⟩ := injective (show pair p q = pair a b from hit)
      exact v
    have hp := v.1
    have hq := v.2.1
    by_cases one : p=1
    · subst p
      exact False.elim (unit_exclusion q (by omega : 0<t) a b hit)
    obtain ⟨u,pos,go,none⟩ := first p q (by omega) hq
    by_cases short : t<u
    · exact False.elim (none t (by omega) short a b hit)
    rw [show t=u+(t-u) by omega,run_add,go] at hit
    by_cases ok : p.Prime ∧ q.Prime
    · rw [ite_eq_left ok] at hit
      exact ih (t-u) (by omega) (merge v ok) hit
    rw [ite_eq_right ok] at hit
    exact ih (t-u) (by omega) (decrement v (by omega) ok) hit

theorem necessary (first : First) (hit : run step blank t = pair p q) : Valid p q := by
  by_cases short : t<26
  · exact False.elim (boot_exclusion short p q hit)
  rw [show t=26+(t-26) by omega,run_add,boot] at hit
  exact follow first initial hit

/-- A descent of k failures reaches the desired pair without skipping
an earlier successful split. -/
theorem descent (v : Valid p q) (k r : ℕ) (hr : 2≤r) (e : q=k+r) :
    Go (pair (p+k) r) (pair p q) := by
  induction k generalizing r with
  | zero =>
    rw [Nat.zero_add] at e
    rw [e,Nat.add_zero]
    exact stay _
  | succ k ih =>
    have l := v.1
    have bad : ¬((p+(k+1)).Prime ∧ r.Prime) := by
      intro ok
      have := v.2.2.2.2 _ _ ok.1 ok.2 (by omega)
      omega
    have g := ordinary_checked.1 _ _ (by omega) hr bad
    rw [show p+(k+1)-1=p+k by omega] at g
    exact chain (weaken g) (ih (r+1) (by omega) (by omega))

theorem sufficient (h : Valid p q) : Go blank (pair p q) := by
  have hp := h.1
  have hq := h.2.1
  have ev := h.2.2.1
  apply chain (reach_layer ordinary_checked ev (by omega) h.2.2.2.1)
  rw [show p+q-2=p+(q-2) by omega]
  exact descent h _ _ (by decide) (by omega)

theorem reach_iff (first : First) (p q : ℕ) : Go blank (pair p q) ↔ Valid p q := by
  refine ⟨?_,sufficient⟩
  rintro ⟨t,hit⟩
  exact necessary first hit

theorem full_reach_iff (first : First) (p q : ℕ) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔ Valid p q := by
  simp only [full_pair_iff]
  exact reach_iff first p q

theorem valid_bad (v : Valid p q) (le : p≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    FirstBad (p+q) := by
  obtain ⟨l,r,ev,prev,cap⟩ := v
  refine ⟨ev,by omega,?_,prev⟩
  rintro ⟨a,b,ha,hb,e⟩
  have x := cap a b ha hb e.symm
  have y := cap b a hb ha (by omega)
  exact bad ⟨by rwa [show p=a by omega],by rwa [show q=b by omega]⟩

theorem valid_of_bad (hp : 1≤p) (hq : 2≤q) (h : FirstBad (p+q)) : Valid p q := by
  refine ⟨hp,hq,h.1,h.2.2.2,?_⟩
  intro a b pa pb e
  exact False.elim (h.2.2.1 ⟨a,b,pa,pb,e.symm⟩)

theorem bad_iff (first : First) (hp : 1≤p) (hq : 2≤q)
    (le : p≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    Go blank (pair p q) ↔ FirstBad (p+q) :=
  (reach_iff first p q).trans ⟨fun v => valid_bad v le bad,valid_of_bad hp hq⟩

theorem full_bad_iff (first : First) (hp : 1≤p) (hq : 2≤q)
    (le : p≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    (∃ t, run fullStep fullBlank t = fullPair p q) ↔ FirstBad (p+q) := by
  simp only [full_pair_iff]
  exact bad_iff first hp hq le bad
end New18.Checkpoint
#print axioms New18.Checkpoint.boot_exclusion
#print axioms New18.Checkpoint.unit_exclusion
#print axioms New18.Checkpoint.necessary
#print axioms New18.Checkpoint.sufficient
#print axioms New18.Checkpoint.reach_iff
#print axioms New18.Checkpoint.full_reach_iff
#print axioms New18.Checkpoint.bad_iff
#print axioms New18.Checkpoint.full_bad_iff
