import SparseBound
import CascadeExample
/-! A two-mark launcher. The right mark enters Q, which builds a fresh
end marker. Three consecutive left-composite reductions put the head at
the ordinary q=3 entry. No later tape bits are supplied. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 16384
namespace TM17.Cascade.Sparse

def seed (n : ℕ) (l r : Bits) : Tape 17 :=
  R 16 (zero (n+2) (true::l)) (true::false::false::r)

theorem marks (n : ℕ) (i : ℤ) :
    (view (seed n [] [])).2 i=true ↔ i=0 ∨ i=Int.negSucc (n+2) := by
  match i with
  | .ofNat 0 => exact iff_of_true rfl (Or.inl rfl)
  | .ofNat (k+1) =>
    refine iff_of_false ?_ ?_
    · change [false,false][k]?.getD false≠true
      match k with
      | 0 | 1 | _+2 => exact Bool.false_ne_true
    · rintro (e|e) <;> cases e
  | .negSucc k =>
    change (zero (n+2) [true])[k]?.getD false=true ↔ _
    rw [oneAt]
    exact ⟨fun h => Or.inr (congrArg Int.negSucc h),fun h => by
      rcases h with e|e
      · cases e
      · exact Int.negSucc.inj e⟩

variable {n : ℕ}
theorem openPair (hn : 2≤n) (l r : Bits) :
    Go board (2*n+11) (seed n l r) (pair n 0 l r) := by
  have init : Go board 6 (seed n l r)
      (returnWord (n+1) l (false::true::true::r)) := by rfl
  exact (init.plus (reset (by omega) l _)).time (by omega)

def bootTime (n : ℕ) := 2*n+11 + downTime n + downTime (n-1) + downTime (n-2)

theorem evenComposite (hn : 4≤n) (he : 2 ∣ n) : ¬n.Prime := by
  intro h
  exact (Nat.prime_def_lt'.mp h).2 2 (by decide) (by omega) he

theorem boot (hn : 6≤n) (he : 2 ∣ n) (bad : ¬(n-1).Prime) (l r : Bits) :
    Go board (bootTime n) (seed n l r) (input n l r) := by
  have first := openPair (by omega : 2≤n) l r
  have next := leftComposite (by omega : 3≤n) (evenComposite (by omega) he) 0 l r
  have mid := leftComposite (by omega : 3≤n-1) bad 1 l r
  have last := leftComposite (by omega : 3≤n-2) (evenComposite (by omega) (by omega)) 2 l r
  exact ((first.plus next).plus mid).plus last

theorem family (k : ℕ) :
    Go board (bootTime (6*k+10)) (seed (6*k+10) [] []) (input (6*k+10) [] []) := by
  apply boot (by omega) (by omega)
  intro h
  exact (Nat.prime_def_lt'.mp h).2 3 (by decide) (by omega) (by omega)

/-- The same launch from an even n with n−1 prime meets q=1.
Both end marks are erased. From the stated time on the head runs right. -/
theorem earlyExit (hn : 6≤n) (he : 2 ∣ n) (hp : (n-1).Prime) (l : Bits) :
    Go board (2*n+11 + downTime n + Split.testTime (n-1) + 15)
      (seed n l []) (R 1 (false::true::false::false::true::zero (n-1+1) (true::l)) []) := by
  have first := openPair (by omega : 2≤n) l []
  have next := leftComposite (by omega : 3≤n) (evenComposite (by omega) he) 0 l []
  have g := left (by omega : 2≤n-1) 1 l []
  rw [(test hp.two_le [] []).1.zero.mpr hp] at g
  exact ((first.plus next).plus g).plus (by unfold Go; rfl)

theorem ten : Go board 892 (seed 10 [] []) (pair 7 3 [] []) := by
  exact (family 0).time (by decide +kernel)

theorem sharp :
    (∀ c, AtMostOne c → ∀ p q t l r, run board c t≠some (view (pair p q l r))) ∧
    (∃ c : Config 17, (∀ i, c.2 i=true ↔ i=0 ∨ i= -13) ∧
        run board c 892=some (view (input 10 [] []))) := by
  refine ⟨fun _ h => noPair h, view (seed 10 [] []),?_,iterate_sound ten⟩
  exact marks 10

theorem seededRows (hn : 6≤n) (he : 2 ∣ n) (bad : ¬(n-1).Prime) (k : ℕ)
    (ok : ∀ i, i<k → Good (n+2*i)) (l : Bits) :
    ∃ t, bootTime n+k≤t ∧ run board (view (seed n l [])) t =
      some (view (input (n+2*k) l [])) := by
  obtain ⟨t,b,g⟩ := rows hn he ok l
  refine ⟨bootTime n+t,by omega,?_⟩
  rw [run_add,iterate_sound (boot hn he bad l []),Option.bind_some]
  exact g

theorem firstExit :
    (∀ i, i<44 → Good (10+2*i)) ∧ ¬Good 98 ∧
    ∃ t, 892+44≤t ∧
      run board (view (seed 10 [] [])) t=some (view (pair 89 9 [] [])) ∧
      run board (view (seed 10 [] []))
        (t+(Split.testTime 89+(9+4)+Split.testTime 9+525))=some (view (R 4 tail98 [])) := by
  have h : ∀ i, i<44 → Good (10+2*i) := by
    intro i hi
    rw [show 10+2*i=6+2*(i+2) by omega]
    exact firstRows _ (by omega)
  refine ⟨h,failed.2.1,?_⟩
  obtain ⟨t,b,g⟩ := seededRows (by decide) (by decide) (by decide) 44 h []
  obtain ⟨j,z⟩ := arrives (by decide : 6≤98) [] []
  unfold attempt at z
  rw [failed.1] at z
  have eq : bootTime 10=892 := by decide +kernel
  have e : run board (view (seed 10 [] [])) (t+j)=some (view (pair 89 9 [] [])) := by
    rw [run_add,g,Option.bind_some]
    exact iterate_sound z
  refine ⟨t+j,by omega,e,?_⟩
  rw [run_add,e,Option.bind_some]
  exact iterate_sound exit98

end TM17.Cascade.Sparse
#print axioms TM17.Cascade.Sparse.family
#print axioms TM17.Cascade.Sparse.earlyExit
#print axioms TM17.Cascade.Sparse.sharp
#print axioms TM17.Cascade.Sparse.seededRows
#print axioms TM17.Cascade.Sparse.firstExit
