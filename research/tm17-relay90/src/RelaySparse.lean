import RelayBound
/-! Minimal number of initial marks for access to the Relay pair
configurations. The initial state and the time are unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Relay.Sparse

def AtMostOne (c : Config 17) := ∀ i j, c.2 i=true → c.2 j=true → i=j

theorem countDot (j : ℕ) : marks (zero j [true])=1 := by
  induction j with
  | zero => rfl
  | succ j ih => exact (decomp (false::zero j [true])).trans ih

theorem readDot (j i : ℕ) : (zero j [true])[i]?.getD false=true ↔ i=j := by
  rw [read_rep]
  have bit (a : ℕ) : ([true] : Bits)[a]?.getD false=true ↔ a=0 := by
    cases a with
    | zero => decide
    | succ a => exact iff_of_false (by change false=true → False;decide) (by omega)
  rw [bit]
  simp only [Bool.false_eq_true,and_false,false_or]
  omega

theorem represent {c : Config 17} (h : AtMostOne c) : ∃ x, Safe x ∧ view x=c := by
  by_cases yes : ∃ i, c.2 i=true
  · obtain ⟨i,p⟩ := yes
    have test (j : ℤ) : c.2 j=true ↔ j=i :=
      ⟨fun e => h _ _ e p,fun e => e.symm ▸ p⟩
    cases i with
    | negSucc a =>
      refine ⟨⟨c.1,zero a [true],false,[]⟩,.inl ?_,Prod.ext rfl ?_⟩
      · change marks (zero a [true])+0+0≤1
        rw [countDot]
      funext j
      apply Bool.eq_iff_iff.mpr
      rw [test]
      cases j with
      | negSucc b =>
        rw [Int.negSucc.injEq]
        exact readDot _ _
      | ofNat b =>
        exact iff_of_false (by cases b <;> exact Bool.false_ne_true) (by simp)
    | ofNat a =>
      cases a with
      | zero =>
        refine ⟨⟨c.1,[],true,[]⟩,.inl (by change 0+1+0≤1;decide),Prod.ext rfl ?_⟩
        funext j
        apply Bool.eq_iff_iff.mpr
        rw [test]
        match j with
        | .negSucc b => exact iff_of_false Bool.false_ne_true (by simp)
        | .ofNat 0 => exact iff_of_true rfl rfl
        | .ofNat (b+1) => exact iff_of_false Bool.false_ne_true (by simp;omega)
      | succ a =>
        refine ⟨⟨c.1,[],false,zero a [true]⟩,.inl ?_,Prod.ext rfl ?_⟩
        · change 0+0+marks (zero a [true])≤1
          rw [countDot]
        funext j
        apply Bool.eq_iff_iff.mpr
        rw [test]
        match j with
        | .negSucc b => exact iff_of_false Bool.false_ne_true (by simp;omega)
        | .ofNat 0 => exact iff_of_false Bool.false_ne_true (by simp;omega)
        | .ofNat (b+1) =>
          rw [Int.ofNat.injEq,Nat.succ.injEq]
          exact readDot _ _
  refine ⟨vacant c.1,.inl (by change 0+0+0≤1;decide),?_⟩
  rw [view_vacant]
  refine Prod.ext rfl ?_
  funext i
  exact (Bool.eq_false_iff.mpr (fun hi => yes ⟨i,hi⟩)).symm

theorem noMarch {c : Config 17} (h : AtMostOne c) (t p : ℕ) (hp : 1≤p) (l r : Bits) :
    run table c t ≠ some (view (march p l r)) := by
  obtain ⟨x,safe,rfl⟩ := represent h
  obtain ⟨y,v,e⟩ := forever safe t
  rw [e]
  intro hit
  have eq := Option.some.inj hit
  have state : y.s=15 := congrArg Prod.fst eq
  have head : y.here=true := congrArg (fun z : Config 17 => z.2 0) eq
  obtain ⟨j,rfl⟩ : ∃ j,p=j+1 := ⟨p-1,by omega⟩
  have prev : y.left[0]?.getD false=true :=
    congrArg (fun z : Config 17 => z.2 (.negSucc 0)) eq
  unfold Safe at v
  rw [state,head,decomp y.left] at v
  have b : bit y.left 0=1 := by unfold bit;rw [prev];rfl
  simp [Good,b] at v
  omega

theorem noPair {c : Config 17} (h : AtMostOne c) (t p q : ℕ) (hp : 1≤p) (l r : Bits) :
    run table c t ≠ some (view (pair p q l r)) := noMarch h t p hp l _

theorem required {c : Config 17} {t p q : ℕ} {l r : Bits} (hp : 1≤p)
    (hit : run table c t = some (view (pair p q l r))) :
    ∃ i j, i≠j ∧ c.2 i=true ∧ c.2 j=true := by
  by_contra! no
  exact noPair (c:=c) (fun i j hi hj => by_contra (fun neq => no i j neq hi hj))
    t p q hp l r hit

theorem sharp :
    (∀ i, seed.2 i=true ↔ i=9 ∨ i=10) ∧
    run table seed 399 = some (view (pair 7 3 [] [])) ∧
    ∀ c : Config 17, AtMostOne c → ∀ t, run table c t ≠ some (view (pair 7 3 [] [])) :=
  ⟨fun _ => by simp [seed], boot,fun _ h t => noPair h t 7 3 (by decide) [] []⟩

end TM17.Relay.Sparse
#print axioms TM17.Relay.Sparse.noPair
#print axioms TM17.Relay.Sparse.required
#print axioms TM17.Relay.Sparse.sharp
