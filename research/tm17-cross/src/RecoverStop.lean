import RecoverRange
/-! An exact decision for one row. E1 is the failure outlet and Q0 is
the success outlet. Neither outlet provides a reset for another row. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Recover
variable (q0 : Slot) (l r : Bits) {x y : Tape 17} {n a b p u k : ℕ}

def Protected (s : ℕ) : Prop :=
  ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=s ∧ (j<11 ∨ ¬(i+2).Prime)

def Failed (t : Tape 17) : Prop :=
  ∃ z, Run (table q0) t z ∧ z.s=4 ∧ z.here=true

theorem prepend {t : ℕ} (g : Go (table q0) t x y) (h : Failed q0 y) : Failed q0 x := by
  obtain ⟨z,f,s,b⟩ := h
  exact ⟨z,(Run.ofGo g).trans f,s,b⟩

theorem finalThree (q : ℕ) :
    Failed q0 (L 2 (false::pre 3 l) (one (q+1) (false::r))) := by
  let z := one (q+1) (false::r)
  let out : Tape 17 := ⟨4,true::false::false::l,true,false::true::false::z⟩
  exact ⟨out,⟨15,by rfl⟩,rfl,rfl⟩

theorem thinThree (pos : 1≤k) :
    Failed q0 (entry 3 1 k l r) := by
  have g := primeTest q0 (by decide : Nat.Prime 3) (false::l) (code 1 k r)
  have d : Go (table q0) 3 (R 3 (pre 3 l) (false::code 1 k r))
      (gate (k+1) k (pre 3 l) r) := by
    unfold gate
    rw [show k+1+1-k=2 by omega];rfl
  exact prepend q0 ((g.plus d).plus (back q0 pos (by omega : k+1≤k+1) _ _))
    (finalThree q0 l r _)

theorem rightThree (hu : 2≤u) (bad : ¬Nat.Prime (u+k)) :
    Failed q0 (entry 3 u k l r) := by
  obtain ⟨h,g⟩ := both q0 (by decide : Nat.Prime 3) hu k l r
  have pos : 1≤Split.mark (u+k) :=
    Nat.one_le_iff_ne_zero.mpr (fun e => bad (h.zero.mp e))
  exact prepend q0 (g.plus (back q0 pos h.proper.le _ _)) (finalThree q0 l r _)

theorem down (no : ¬Protected n) (p3 : 3≤p) (eq : p+(u+k)=n)
    (one : 1≤u) (two : 2≤u+k)
    (prev : 10≤u+k → ¬(p+1).Prime) (last : 11≤u+k → (p+2).Prime → u=1) :
    Failed q0 (entry p u k l r) := by
  induction p using Nat.strong_induction_on generalizing u k with
  | ind p ih =>
    by_cases hp : p.Prime
    · have miss : 2≤u → ¬Nat.Prime (u+k) := by
        intro full hq
        apply no
        refine ⟨_,_,hp,hq,eq,?_⟩
        by_cases small : u+k<11
        · exact .inl small
        exact .inr (fun h => (by have := last (by omega) h;omega))
      by_cases small : p=3
      · subst p
        by_cases thinU : u=1
        · subst u;exact thinThree q0 l r (by omega)
        exact rightThree q0 l r (by omega) (miss (by omega))
      have odd := hp.eq_two_or_odd
      have prev' : ¬(p-2+1).Prime := by
        intro h
        have := h.eq_two_or_odd
        omega
      have g := ih (p-2) (by omega) (u:=1) (k:=u+k+1) (by omega) (by omega)
        (by decide) (by omega) (fun _ => prev') (fun _ _ => rfl)
      by_cases tiny : u=1
      · subst u
        rw [show 1+k+1=k+2 by omega] at g
        exact prepend q0 (thin q0 hp (by omega) (by omega) _ _) g
      exact prepend q0 (right q0 hp (by omega) (by omega) (miss (by omega)) _ _) g
    have le : 4≤p := by
      by_contra! small
      obtain rfl : p=3 := by omega
      exact hp (by decide)
    have g := ih (p-1) (by omega) (u:=u+1) (k:=k) (by omega) (by omega)
      (by omega) (by omega) (fun _ => by rwa [show p-1+1=p by omega])
      (fun a h => (prev (by omega) (by rwa [show p+1=p-1+2 by omega])).elim)
    exact prepend q0 (left q0 (by omega) hp _ _ _ _) g

theorem failRow (large : 4≤n) (no : ¬Protected n) :
    Failed q0 (beginRow l r n) := by
  have bigger : 5≤n := by
    by_contra! small
    obtain rfl : n=4 := by omega
    exact no ⟨2,2,by decide,by decide,rfl,.inl (by decide)⟩
  exact down q0 l (false::false::r) no (p:=n-2) (u:=2) (k:=0)
    (by omega) (by omega) (by decide) (by decide) (by intros;omega) (by intros;omega)

end TM17.Recover
#print axioms TM17.Recover.failRow

