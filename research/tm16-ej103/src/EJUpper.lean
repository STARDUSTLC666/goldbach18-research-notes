import EJClassify
/-! Uniform cutoff for all states, independent of the size of the left tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

theorem delayed {d t : ℕ} {z : Option ℕ} (e : delay d z=some t) :
    ∃ k, z=some k ∧ t=d+k := by
  cases z with
  | none => contradiction
  | some k => exact ⟨k,rfl,(Option.some.inj e).symm⟩

theorem beadBound (r : Bits) (t : ℕ) (e : bead r=some t) : t+6 ≤ 5*r.length := by
  induction h : r.length using Nat.strongRecOn generalizing r t with
  | ind n ih =>
    cases r with
    | nil => rw [bead] at e;contradiction
    | cons b r =>
      cases b
      · rw [bead] at e
        obtain ⟨k,w,eq⟩ := delayed e
        have := ih r.length (by simp at h;omega) r k w rfl
        simp at h
        omega
      cases r with
      | nil => rw [bead] at e;contradiction
      | cons b r =>
        cases b
        · rw [bead] at e
          obtain ⟨k,w,eq⟩ := delayed e
          have f := ih (true::r).length (by simp at h ⊢;omega) (true::r) k w rfl
          simp at f h
          omega
        · rw [bead] at e
          split at e
          · contradiction
          · have := Option.some.inj e
            simp at h
            omega

theorem longBead (k : ℕ) (r : Bits) : bead (pad true (k+3) r)=none := by
  rw [pad_s,pad_s,pad_s,bead]
  rfl

theorem rewindBound (l r : Bits) (t : ℕ) (e : rewind l r=some t) :
    t≤13 ∨ t≤5*r.length+5 := by
  unfold rewind at e
  obtain ⟨k,w,eq⟩ := delayed e
  generalize leftRun l = j at w eq
  by_cases small : j ≤ 1
  · have h := beadBound _ _ w
    simp [pad] at h
    omega
  by_cases two : j=2
  · subst j
    rw [pad_s,pad_s,bead] at w
    split at w
    · contradiction
    · have := Option.some.inj w
      omega
  rw [show j=j-3+3 by omega,longBead] at w
  contradiction

theorem rewindOne (l r : Bits) (t : ℕ) (e : rewind l (true::r)=some t) :
    t≤10 ∨ t+3≤5*(r.length+1) := by
  unfold rewind at e
  obtain ⟨k,w,eq⟩ := delayed e
  rw [pad_append] at w
  generalize leftRun l = j at w eq
  cases j with
  | zero =>
    have h := beadBound _ _ w
    simp [pad] at h
    omega
  | succ j =>
    cases j with
    | zero =>
      rw [pad_s,pad_s,bead] at w
      split at w
      · contradiction
      · have := Option.some.inj w
        omega
    | succ j => rw [longBead] at w;contradiction

theorem rewindTwo (l r : Bits) (t : ℕ) (e : rewind l (true::true::r)=some t) :
    t=7 := by
  unfold rewind at e
  obtain ⟨k,w,eq⟩ := delayed e
  rw [pad_append,pad_append] at w
  generalize leftRun l = j at w eq
  cases j with
  | zero =>
    rw [pad_s,pad_s,bead] at w
    split at w
    · contradiction
    · have := Option.some.inj w
      omega
  | succ j => rw [longBead] at w;contradiction

theorem oBound (l : Bits) (t : ℕ) (e : atO l=some t) : t=0 := by
  unfold atO at e
  split at e
  · contradiction
  · exact (Option.some.inj e).symm

theorem qBound (l r : Bits) (t : ℕ) (e : readQ l r=some t) :
    t≤13 ∨ t≤5*r.length := by
  unfold readQ at e
  split at e
  · obtain ⟨k,w,eq⟩ := delayed e
    have := oBound _ _ w
    omega
  · have h := rewindBound _ _ _ e
    rw [List.length_tail] at h
    omega

theorem pBound (l r : Bits) (t : ℕ) (e : fromP l r=some t) :
    t≤11 ∨ t+2≤5*r.length := by
  unfold fromP readP readQ at e
  split at e
  · split at e
    · contradiction
    obtain ⟨k,w,eq⟩ := delayed e
    have := oBound _ _ w
    omega
  · obtain ⟨k,w,eq⟩ := delayed e
    split at w
    · obtain ⟨j,h,eq'⟩ := delayed w
      have := oBound _ _ h
      omega
    · have h := rewindOne _ _ _ w
      rw [List.length_tail] at h
      omega

theorem dBound (l r : Bits) (t : ℕ) (e : fromD l r=some t) : t≤9 := by
  unfold fromD at e
  split at e
  · obtain ⟨k,w,eq⟩ := delayed e
    cases b : front l <;> rw [b] at w
    · change delay 1 (readQ l.tail.tail (front l.tail::true::true::r.tail))=some k at w
      obtain ⟨j,h,eq'⟩ := delayed w
      unfold readQ at h
      split at h
      · obtain ⟨z,g,eq''⟩ := delayed h
        have := oBound _ _ g
        omega
      · have := rewindTwo _ _ _ h
        omega
    · contradiction
  · contradiction

theorem kBound (l r : Bits) (t : ℕ) (e : fromK l r=some t) : t≤10 := by
  unfold fromK at e
  split at e
  · obtain ⟨k,w,eq⟩ := delayed e
    have := dBound _ _ _ w
    omega
  · contradiction

theorem aBound (l r : Bits) (t : ℕ) (e : fromA l r=some t) : t≤11 := by
  unfold fromA at e
  split at e
  · contradiction
  · obtain ⟨k,w,eq⟩ := delayed e
    have := kBound _ _ _ w
    omega

theorem upper (s : S) (l r : Bits) (t : ℕ) (e : Stops step (view ⟨s,l,r⟩) t) :
    t ≤ max 13 (5*r.length) := by
  rw [halting] at e
  cases s <;> simp only [predict] at e <;> try contradiction
  · have := aBound _ _ _ e
    omega
  · have := dBound _ _ _ e
    omega
  · unfold fromE at e
    split at e
    · obtain ⟨k,w,eq⟩ := delayed e
      have h := pBound _ _ _ w
      rw [List.length_tail] at h
      omega
    · obtain ⟨k,w,eq⟩ := delayed e
      have h := beadBound _ _ w
      rw [List.length_tail] at h
      omega
  · unfold fromI at e
    split at e
    · contradiction
    · obtain ⟨k,w,eq⟩ := delayed e
      have := aBound _ _ _ w
      omega
  · have := kBound _ _ _ e
    omega
  · have := oBound _ _ e
    omega
  · have := pBound _ _ _ e
    omega
  · have := qBound _ _ _ e
    omega

end TM103.Stack
#print axioms TM103.Stack.upper
