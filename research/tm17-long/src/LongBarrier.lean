import LongTape
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-! # The right-branch defect is permanent on an infinite family
The last zero in the terminal word stays visible after *two* right
rejections. A visit to either intended successor would change it.
-/
set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace TM17.Long
variable {q j : ℕ}

def terminal (q : ℕ) (r : Bits) : Tape 17 :=
  ⟨4,[true,false,false,false],true,false::one q (false::r)⟩

theorem unitZ (q : ℕ) (r : Bits) : Go table 1 (pairZ 1 q [] r) (terminal q r) := by rfl

theorem stops (q : ℕ) (r : Bits) : step table (view (terminal q r))=none := by rfl

theorem pathOne (q : ℕ) : run table (pair 1 q) 1=some (view (terminal q [])) := by
  have h := iterate_sound (unitZ q [])
  rwa [viewPair (by decide : 1≤1) q allZero_nil allZero_nil] at h

theorem pathTwo (hq : 2≤q) (bad : ¬q.Prime) :
    run table (pair 2 q) (rightTime 2 q+1)=some (view (terminal q [true])) := by
  have h := iterate_sound ((rightZ Nat.prime_two hq bad [] []).plus (unitZ q [true]))
  rwa [viewPair (by decide : 1≤2) q allZero_nil allZero_nil] at h

theorem pathThree (hq : 2≤q) (bad : ¬q.Prime) :
    run table (pair 3 q) (rightTime 3 q+rightTime 2 q+1)=
      some (view (terminal q [true,true])) := by
  have a := rightZ (by decide : Nat.Prime 3) hq bad [] []
  have b := rightZ Nat.prime_two hq bad [] [true]
  have h := iterate_sound ((a.plus b).plus (unitZ q [true,true]))
  rwa [viewPair (by decide : 1≤3) q allZero_nil allZero_nil] at h

theorem terminal_ne (lt : q<j) (r s : Bits) :
    view (terminal q r)≠view (terminal j s) := by
  intro he
  have h : (view (terminal j s)).2 (Int.ofNat (q+2))=true := by
    change (rep true j (false::s))[q]?.getD false=true
    exact (read_rep true j q (false::s)).mpr (.inl ⟨lt,rfl⟩)
  rw [←he] at h
  change (rep true q (false::r))[q]?.getD false=true at h
  simp [read_rep] at h

private theorem cutoff {M : Machine 17} {x y : Config 17} {t : ℕ}
    (path : run M x t=some y) (stop : step M y=none) (u : ℕ) (lt : t<u) :
    run M x u=none := by
  rw [show u=t+(1+(u-t-1)) by omega,run_add,path,Option.bind_some,run_add]
  change (step M y).bind _=none
  rw [stop];rfl

theorem differentStops {M : Machine 17} {x y u v : Config 17} {t s : ℕ}
    (px : run M x t=some u) (hx : step M u=none)
    (py : run M y s=some v) (hy : step M v=none) (ne : u≠v) :
    ¬reaches M x y := by
  rintro ⟨j,_,path⟩
  have e : run M x (j+s)=some v := by rw [run_add,path,Option.bind_some,py]
  rcases lt_trichotomy t (j+s) with lt|eq|gt
  · rw [cutoff px hx _ lt] at e; contradiction
  · rw [←eq,px] at e; exact ne (Option.some.inj e)
  · rw [cutoff e hy _ gt] at px; contradiction

theorem missTwo (hq : 2≤q) (bad : ¬q.Prime) (lt : q<j) :
    ¬reaches table (pair 2 q) (pair 1 j) :=
  differentStops (pathTwo hq bad) (stops _ _) (pathOne j) (stops _ _) (terminal_ne lt _ _)

theorem missThree (hq : 2≤q) (bad : ¬q.Prime) (lt : q<j) (second : ¬j.Prime) :
    ¬reaches table (pair 3 q) (pair 2 j) ∧ ¬reaches table (pair 3 q) (pair 1 j) :=
  ⟨differentStops (pathThree hq bad) (stops _ _) (pathTwo (by omega) second)
      (stops _ _) (terminal_ne lt _ _),
   differentStops (pathThree hq bad) (stops _ _) (pathOne j)
      (stops _ _) (terminal_ne lt _ _)⟩

/-- In particular every odd composite q ≥ 3 gives an even test sum,
and neither decrement by one nor decrement by two is attainable. -/
theorem missOdd (hq : 3≤q) (odd : q%2=1) (bad : ¬q.Prime) :
    ¬reaches table (pair 3 q) (pair 2 (q+1)) ∧
    ¬reaches table (pair 3 q) (pair 1 (q+2)) := by
  have next : ¬Nat.Prime (q+1) := by
    intro prime
    have d : 2∣q+1 := Nat.dvd_iff_mod_eq_zero.mpr (by omega)
    have ne := (Nat.prime_def_lt'.mp prime).2 2 (by decide) (by omega)
    exact ne d
  exact ⟨(missThree (by omega) bad (Nat.lt_succ_self _) next).1,
    differentStops (pathThree (by omega) bad) (stops _ _) (pathOne _)
      (stops _ _) (terminal_ne (by omega) _ _)⟩

theorem missNine :
    ¬reaches table (pair 3 9) (pair 2 10) ∧ ¬reaches table (pair 3 9) (pair 1 11) :=
  missOdd (by decide) (by decide) (by decide)

end TM17.Long
#print axioms TM17.Long.unitZ
#print axioms TM17.Long.pathTwo
#print axioms TM17.Long.pathThree
#print axioms TM17.Long.missTwo
#print axioms TM17.Long.missThree
#print axioms TM17.Long.missOdd
#print axioms TM17.Long.missNine
