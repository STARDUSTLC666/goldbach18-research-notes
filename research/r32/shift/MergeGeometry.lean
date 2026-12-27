import Sesame7EarlierResidue
/-! Geometry of a two-block merger, with no budget for preprocessing assumed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace SesameDown.Speed

variable {k : ℕ} {M : Machine k} {x y : Config k} {n : ℕ}

/-- One move in the same relative coordinates as SesameDown.step. -/
def push (x : Config k) (w d : Bool) (s : Fin k) : Config k :=
  (s,fun i => let j := i + (if d then 1 else -1)
              if j=0 then w else x.2 j)

lemma advance (h : run M x (n+1) = some y) :
    ∃ w d s, act M x.1 (x.2 0) = some (w,d,s) ∧
      run M (push x w d s) n = some y := by
  rw [Nat.add_comm,run_add] at h
  change (step M x).bind _ = _ at h
  change ((act M x.1 (x.2 0)).map fun m => push x m.1 m.2.1 m.2.2).bind _ = _ at h
  cases e : act M x.1 (x.2 0) with
  | none => rw [e] at h; contradiction
  | some m =>
    obtain ⟨w,d,s⟩ := m
    rw [e] at h
    exact ⟨w,d,s,rfl,h⟩

/-- Reverse numbering of a leftward pass. Each location between 1 and n
is read once. The read and written bits are fixed by the two endpoint tapes. -/
def Pass (M : Machine k) (x : Config k) (n : ℕ) (y : Config k) : Prop :=
  ∃ f : ℕ → Fin k, f 0 = y.1 ∧ f n = x.1 ∧
    ∀ j : ℕ, 1 ≤ j → j ≤ n →
      act M (f j) (x.2 ((j:ℤ)-n)) = some (y.2 j,false,f (j-1))

/-- Count rightward moves. Cells strictly beyond the rightward budget or
at least the whole duration to the left cannot be written. A zero count
forces a pass with an exact trace. -/
theorem travel (h : run M x n = some y) :
    ∃ r : ℕ, r ≤ n ∧ (r=0 → Pass M x n y) ∧
      ∀ i : ℤ, ((r:ℤ) < i ∨ i ≤ -(n:ℤ) ∨ i < (r:ℤ)-n) → y.2 (i+n-2*r) = x.2 i := by
  induction n generalizing x with
  | zero =>
    change some x = some y at h
    cases h
    exact ⟨0,le_rfl,fun _ => ⟨fun _ => y.1,rfl,rfl,by intros;omega⟩,by simp⟩
  | succ n ih =>
    obtain ⟨w,d,s,eq,path⟩ := advance h
    obtain ⟨r,le,a,g⟩ := ih path
    cases d with
    | true =>
      refine ⟨r+1,by omega,by omega,?_⟩
      intro i hi
      have e := g (i-1) (by omega)
      simp [push, show i ≠ 0 by omega] at e
      rw [show i+↑(n+1)-2*(↑(r+1):ℤ) = i-1+n-2*r by omega]
      exact e
    | false =>
      refine ⟨r,by omega,?_,?_⟩
      · intro h0
        subst r
        have v := g 1 (.inl (by decide))
        have b : y.2 (↑(n+1):ℤ) = w := by
          rw [show (↑(n+1):ℤ) = 1+n-2*(↑(0:ℕ):ℤ) by omega]
          exact v
        obtain ⟨f,fy,fs,acts⟩ := a rfl
        refine ⟨fun j => if j=n+1 then x.1 else f j,by simpa,by simp,?_⟩
        intro j jl ju
        by_cases u : j=n+1
        · subst j
          simp only [Nat.add_sub_cancel, show n ≠ n+1 by omega,
            sub_self,fs,b]
          exact eq
        have p := acts j jl (by omega)
        have vj : (j:ℤ)-n + -1 ≠ 0 := by omega
        simp only [push,Bool.false_eq_true,ite_false,ite_eq_right vj] at p
        simp only [ite_eq_right u, ite_eq_right (show j-1≠n+1 by omega)]
        rw [show (j:ℤ)-↑(n+1)=j-n+ -1 by omega]
        exact p
      intro i hi
      have e := g (i+1) (by omega)
      have u : i+1+ -1 ≠ 0 := by omega
      simp only [push,Bool.false_eq_true,ite_false,ite_eq_right u] at e
      rw [show i+1+ -1 = i by omega] at e
      rw [show i+↑(n+1)-2*(r:ℤ) = i+1+n-2*r by omega]
      exact e

/-- Postcondition of the two prime trials, just before reading D0. -/
def gate (d : Fin k) (p q : ℕ) : Config k :=
  (d, fun i => decide ((-(p:ℤ)-q-2 ≤ i ∧ i ≤ -(q:ℤ)-3) ∨ (-(q:ℤ) ≤ i ∧ i ≤ -1)))

theorem gate_view (d : Fin k) (p q : ℕ) :
    view (R d (one q (false::false::one p [false])) [false]) = gate d p q := by
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [gate,decide_eq_true_eq]
  cases i with
  | negSucc j =>
    change (rep true q (rep false 2 (rep true p (rep false 1 []))))[j]?.getD false = true ↔ _
    simp [read_rep]
    omega
  | ofNat j =>
    cases j with
    | zero => simp [view,R];omega
    | succ j =>
      change ([] : Bits)[j]?.getD false = true ↔ _
      simp
      omega

variable {d o : Fin k} {p q t : ℕ}
def startPass (d o : Fin k) (p q : ℕ) (w : Bool) (s : Fin k) : Config k :=
  push (push (gate d p q) false true o) w true s

/-- The absolute geometric minimum forces two initial right moves and
a single uninterrupted return to the left. No restrictions on the
controller or the number of states are needed beyond the D0 wire. -/
theorem fast_path (wire : act M d false = some (false,true,o))
    (path : run M (gate d p q) t = some (pair o (p+q) 2)) (limit : t ≤ p+q+6) :
    t=p+q+6 ∧ ∃ w s, act M o false = some (w,true,s) ∧
      Pass M (startPass d o p q w s) (p+q+4) (pair o (p+q) 2) := by
  have zero : (gate d p q).2 0 = false := by simp [gate];omega
  have first : (pair o (p+q) 2).2 0 = true := by simp [pair];omega
  have last : (pair o (p+q) 2).2 ((p:ℤ)+q+4) = true := by
    simp only [pair,decide_eq_true_eq];omega
  cases t with
  | zero =>
    rw [Option.some.inj (show some (gate d p q) = _ from path),first] at zero
    contradiction
  | succ t =>
    obtain ⟨w,b,s,eq,path⟩ := advance path
    change act M d _ = _ at eq
    rw [zero,wire] at eq
    cases eq
    have z : (push (gate d p q) false true o).2 0 = false := by simp [push,gate]
    cases t with
    | zero =>
      rw [Option.some.inj (show some (push (gate d p q) false true o) = _ from path),first] at z
      contradiction
    | succ n =>
      obtain ⟨w,b,s,a,g⟩ := advance path
      rw [z] at a
      change act M o false = _ at a
      obtain ⟨r,_,f,u⟩ := travel g
      let i : ℤ := (p:ℤ)+q+4-n+2*r
      have hi : (r:ℤ) ≤ i := by unfold i;omega
      have h : (r:ℤ) < i →
          (push (push (gate d p q) false true o) w b s).2 i = true := by
        intro he
        rw [← u i (.inl he), show i+n-2*r = (p:ℤ)+q+4 by unfold i;omega]
        exact last
      have ir : i ≤ 1 := by
        by_contra! big
        have l := h (by unfold i at *;omega)
        cases b <;> simp [push,gate] at l <;> split_ifs at l <;> omega
      have hr : r=0 := by unfold i at *;omega
      subst r
      cases b
      · have e := u (-(n:ℤ)) (.inr (.inl le_rfl))
        simp only [Int.ofNat_zero,mul_zero,sub_zero,neg_add_cancel,first] at e
        simp [push,gate] at e
        split_ifs at e <;> omega
      have hn : n=p+q+4 := by
        by_contra ne
        have v := h (by unfold i at *;omega)
        simp [push,gate] at v
        split_ifs at v <;> omega
      subst n
      exact ⟨by omega,w,s,a,f rfl⟩

theorem gate_floor (wire : act M d false = some (false,true,o))
    (path : run M (gate d p q) t = some (pair o (p+q) 2)) : p+q+6 ≤ t := by
  by_contra! h
  have := (fast_path wire path (by omega)).1
  omega

end SesameDown.Speed
#print axioms SesameDown.Speed.fast_path
#print axioms SesameDown.Speed.gate_floor
