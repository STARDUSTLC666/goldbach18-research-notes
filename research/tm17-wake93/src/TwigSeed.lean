import TwigDepth
/-! The head starts in O. One mark programs an arbitrary first argument.
The finite zero suffix is invisible to the infinite tape semantics. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM17.Twig

def seed (n : ℕ) : Config 16 :=
  (14, fun i : ℤ => decide (i= -(n:ℤ)-2))

def initial (n : ℕ) (r : Bits) :=
  L (k:=16) 14 (zero (n+2) [true,false]) (false::r)

theorem oneMark (n : ℕ) {r : Bits} (hr : AllZero r) : view (initial n r)=seed n := by
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [seed,decide_eq_true_eq]
  cases i with
  | ofNat j =>
    cases j with
    | zero =>
      change false=true ↔ _
      simp
      omega
    | succ j =>
      change (false::r)[j]?.getD false=true ↔ _
      rw [allZero_cons hr]
      simp
      omega
  | negSucc j =>
    change (zero (n+1) [true,false])[j]?.getD false=true ↔ _
    have h (i : ℕ) : ([true,false])[i]?.getD false=true ↔ i=0 := by
      cases i with
      | zero => decide
      | succ i =>
        change ([false])[i]?.getD false=true ↔ _
        rw [allZero_cons allZero_nil]
        simp
    rw [read_rep,h]
    simp
    omega

theorem boot (n : ℕ) (r : Bits) :
    Go machine (n+3) (initial n r) (front n [] r) := by
  have a := Go.sweepL (show act machine 14 false=some (true,false,14) from rfl)
    (n+2) [true,false] (false::r)
  have b : Go machine 1
      (L 14 [true,false] (one (n+2) (false::r))) (front n [] r) := rfl
  exact a.plus b

theorem launch (n : ℕ) :
    run machine (seed n) (n+3)=some (view (front n [] [])) := by
  rw [←oneMark n allZero_nil]
  exact iterate_sound (boot _ _)

theorem unseeded (t : ℕ) :
    run machine (blank 14) t=some (view (L 14 [] (one t []))) := by
  rw [←view_vacant]
  apply iterate_sound
  induction t with
  | zero => rfl
  | succ t ih =>
    exact Go.plus ih (show Go machine 1 (L 14 [] (one t [])) (L 14 [] (one (t+1) [])) from rfl)

variable {n t : ℕ} {ps : List ℕ}

theorem Chain.launch (h : Chain n ps t) {r : Bits} (hr : AllZero r) :
    ∃ u, n+3≤u ∧ TM17.run machine (seed n) u=some (view (front t (save ps []) r)) := by
  obtain ⟨u,g⟩ := h.run [] r
  refine ⟨n+3+u,by omega,?_⟩
  rw [←oneMark n (allZero_zero ps.length hr)]
  exact iterate_sound ((boot n _).plus g)

theorem depth (k t : ℕ) (odd : t%2=1) :
    ∃ n ps u, n%2=1 ∧ ps.length=k ∧ Chain n ps t ∧ n+3≤u ∧
      n=ps.sum+k+t ∧ (∀ p ∈ ps, Nat.Prime p) ∧
      (save ps []).length=n-t+k ∧ (save ps []).count true=k ∧
      run machine (seed n) u=some (view (front t (save ps []) [])) := by
  obtain ⟨n,ps,hn,hk,h⟩ := towers k t odd
  obtain ⟨u,hu,g⟩ := h.launch allZero_nil
  obtain ⟨sz,pr⟩ := h.sum
  obtain ⟨len,wt⟩ := saved ps []
  simp only [List.length_nil,List.count_nil,Nat.add_zero] at len wt
  exact ⟨n,ps,u,hn,hk,h,hu,by omega,pr,by omega,by omega,g⟩

theorem deepStop (k : ℕ) :
    ∃ n ps u, n%2=1 ∧ ps.length=k ∧ Chain n ps 1 ∧ n+42≤u ∧
      run machine (seed n) u=some (view (finish (save ps []) [])) ∧
      step machine (view (finish (save ps []) []))=none ∧
      run machine (seed n) (u+1)=none := by
  obtain ⟨n,ps,hn,hk,h⟩ := towers k 1 (by decide)
  obtain ⟨u,hu,g⟩ := h.launch (allZero_zero 2 allZero_nil)
  have a : run machine (seed n) (u+39)=some (view (finish (save ps []) [])) := by
    rw [run_add,g]
    exact iterate_sound (short (save ps []) [])
  refine ⟨n,ps,u+39,hn,hk,h,by omega,a,stopped _ _,?_⟩
  rw [run_add,a]
  rfl

end TM17.Twig
#print axioms TM17.Twig.oneMark
#print axioms TM17.Twig.launch
#print axioms TM17.Twig.unseeded
#print axioms TM17.Twig.depth
#print axioms TM17.Twig.deepStop
