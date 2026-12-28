import Even68
/-! Exact first return times for every even left composite. The
arithmetic depends only on how often the modulus-two counter wraps. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Up

theorem evenPass (v : Ports) (s t : ℕ) (l r : Bits) :
    Go (core v) (2*s+9) (tick 0 1 s (t+1) l r) (tick 1 0 (s+1) t l r) :=
  ((outward v 0 1 s l (true::one t (false::r))).plus
    (inward v 0 1 s t l r)).time (by omega)

theorem oddPass (v : Ports) (s t : ℕ) (l r : Bits) :
    Go (core v) (2*s+11) (tick 1 0 s (t+1) l r) (tick 0 1 (s+1) t l r) :=
  (((outward v 1 0 s l (true::one t (false::r))).plus (inward v 1 0 s t l r)).plus
    (reset v 2 l (one (s+1) (false::one t (false::r))))).time (by omega)

theorem evenSweep (v : Ports) (m s : ℕ) (l r : Bits) :
    Go (core v) (4*m*m+4*s*m+26*m+4*s+17)
      (tick 0 1 s (2*m+1) l r) (fork 1 0 (s+(2*m+1)) l r) := by
  induction m generalizing s with
  | zero => exact ((evenPass v s 0 l r).plus (done v 1 0 (s+1) l r)).time (by omega)
  | succ m ih =>
    have a := evenPass v s (2*m+2) l r
    have b := oddPass v (s+1) (2*m+1) l r
    have path := (a.plus b).plus (ih (s+2))
    rw [show 2*(m+1)+1=2*m+3 by omega,show s+(2*m+3)=s+2+(2*m+1) by omega]
    exact path.time (by simp only [Nat.mul_add,Nat.add_mul,Nat.mul_one]; omega)

def period (m : ℕ) := 4*m*m+26*m+26

theorem timed (m : ℕ) (l r : Bits) :
    Go partialCore (4*m*m+26*m+25) (seg (2*m+4) l r)
      (factorExit (2*m+4) 2 l r) := by
  have initial : Go partialCore 8 (seg (2*m+4) l r) (tick 0 1 0 (2*m+1) l r) := rfl
  have h := evenSweep (built bare) m 0 l r
  rw [Nat.zero_add (2*m+1)] at h
  exact (initial.plus h).time (by simp only [Nat.mul_zero,Nat.zero_mul];omega)

def First (M : Machine 17) (x : Config 17) (t : ℕ) : Prop :=
  0<t ∧ run M x t=some x ∧ ∀ i, 0<i → i<t → run M x i≠some x

theorem firstReturn (m q : ℕ) :
    First machine (pair 13 (2*m+4) q) (period m) := by
  let tail := one (q+1) [false]
  let last := factorExit (2*m+4) 2 [] tail
  have a : run partialCore (view (pairTape 13 (2*m+4) q [] []))
      (4*m*m+26*m+25)=some (view last) := iterate_sound (timed m [] tail)
  have b : Go machine 1 last (pairTape 13 (2*m+4) q [] []) := rfl
  have c := iterate_sound b
  rw [view_pairTape allZero_nil allZero_nil] at a c
  unfold First period
  refine ⟨by omega,?_,?_⟩
  · rw [show 4*m*m+26*m+26=4*m*m+26*m+25+1 by omega,run_add,(transfer a).1]
    exact c
  · intro i hi lt back
    rw [←Nat.add_sub_of_le (by omega : i ≤ 4*m*m+26*m+25),run_add] at a
    obtain ⟨u,p,_⟩ := Option.bind_eq_some_iff.mp a
    have ⟨g,avoid⟩ := transfer p
    rw [back] at g
    exact avoid hi (congrArg Prod.fst (Option.some.inj g)).symm

theorem at33 : run machine (blank 3) 33=some (pair 13 4 2) := by
  have h : Go machine 33 (R 3 (zero 5 []) (zero 7 []))
      (pairTape 13 4 2 [false] []) := rfl
  rw [←paddedBlank (3 : Fin 17) _ _ (allZero_zero 5 allZero_nil) (allZero_zero 6 allZero_nil),
    ←view_pairTape (allZero_cons allZero_nil) allZero_nil]
  exact iterate_sound h

theorem blankPeriod (n : ℕ) :
    run machine (blank 3) (33+n+26)=run machine (blank 3) (33+n) := by
  have repeat4 : run machine (pair 13 4 2) 26=some (pair 13 4 2) :=
    (firstReturn 0 2).2.1
  rw [show 33+n+26=33+(26+n) by omega,run_add,run_add machine (blank 3) 33 n,at33]
  change run machine (pair 13 4 2) (26+n)=run machine (pair 13 4 2) n
  rw [run_add,repeat4]
  rfl

end TM17.Up
#print axioms TM17.Up.timed
#print axioms TM17.Up.firstReturn
#print axioms TM17.Up.at33
#print axioms TM17.Up.blankPeriod
