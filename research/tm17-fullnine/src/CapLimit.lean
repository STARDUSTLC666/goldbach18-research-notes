import CapTransit
import CapGap
/-! A bounded divisor cap after the first right rejection cannot
justify a reset. The witness family reaches the first rejection
at the same right argument 9 on arbitrarily large even totals. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace TM17.Cap
variable {p b n d : ℕ}

/-- A capped test returns the zero marker whenever it sees no small factor,
even if the operand is composite. -/
theorem blind (o : Hole) (lo : 1 ≤ d) (hi : d < n)
    (rough : ∀ i, 2 ≤ i → i ≤ d → ¬ i ∣ n) (l r : Bits) :
    Go (table o) (time n d) (entry n d l r) (gate n 0 l r) := by
  obtain ⟨a,m,g⟩ := test o lo hi l r
  have eq : a=0 := by
    by_contra ne
    exact rough _ (by omega) m.below m.divisor
  rwa [eq] at g

/-- The earlier candidates in an ordinary descending row all have a
composite left operand. The first prime is paired with the composite 9. -/
structure FirstNine (p : ℕ) : Prop where
  large : 15 < p
  even : 2 ∣ (p+9)
  early : ∀ i, 2 ≤ i → i < 9 → ¬ (p+9-i).Prime
  first : p.Prime
  right : ¬ Nat.Prime 9
  next : ¬ (p-2).Prime
  eleven : Nat.Prime 11

theorem firstNine (g : Gap p b) : FirstNine p := by
  have ge := g.large
  have dv := g.congruent 2 (by omega) (by omega)
  refine ⟨by omega,by omega,?_,g.prime,by decide,g.previous,by decide⟩
  intro i lo hi
  rw [show p+9-i=p+(9-i) by omega]
  exact g.successors _ (by omega) (by omega)

/-- The statement is uniform over all eight unused instructions and all
splits of the new right argument 11. It starts at the specified re-entry,
without claiming that an arbitrary controller reaches this re-entry. -/
theorem falseReset (g : Gap p b) (o : Hole) (lo : 1 ≤ d) (hi : d ≤ b+10)
    {u v : ℕ} (eq : 11=u+v+2) (l r : Bits) :
    Go (table (ctl o)) (gain (p-2) 11 d)
      (entry (p-2) d l (payload u v (false::r)))
      (entry (p+9) 11 l (true::false::r)) := by
  have ge := g.large
  have h := blind (ctl o) lo (show d < p-2 by omega)
    (fun i il ih => g.rough i il (by omega)) l (payload u v (false::r))
  have a := h.plus (startRight o eq (p-2) l (false::r))
  have y := a.plus (passPrime (ctl o) (by decide : Nat.Prime 11)
    (by decide : 1 ≤ 11-1) (by decide) _ _)
  have z := y.plus (reset o (p:=p-2) (by omega) (q:=11) (by decide) l r)
  rwa [show p-2+11=p+9 by omega] at z

theorem boundedReturn (limit bound : ℕ) :
    ∃ p, limit < p ∧ FirstNine p ∧ bound < p-2 ∧
    (∀ d, 2 ≤ d → d ≤ bound → ¬d ∣ p-2) ∧
    ∀ (o : Hole) (d u v : ℕ), 1 ≤ d → d ≤ bound → u+v+2=11 → ∀ l r : Bits,
      run (table (ctl o)) (view (entry (p-2) d l (payload u v (false::r))))
        (gain (p-2) 11 d) = some (view (entry (p+9) 11 l (true::false::r))) := by
  obtain ⟨p,gt,g⟩ := bigGap bound limit
  have ge := g.large
  refine ⟨p,gt,firstNine g,by omega,fun i lo hi => g.rough i lo (by omega),?_⟩
  intro o d u v lo hi eq l r
  exact iterate_sound (falseReset g o lo (by omega) eq.symm l r)

/-- The equality of inputs to this test is exact. After a real rejection
of 9 the tape has the split (u,v)=(8,1), cap 3. -/
theorem concreteReturn (g : Gap p b) (lo : 1 ≤ d) (hi : d < p)
    {u v : ℕ} (eq : 9=u+v+2) (l r : Bits) :
    Go machine (retreatTime p 9 d 2 + gain (p-2) 11 3)
      (entry p d l (payload u v (false::r))) (entry (p+9) 11 l (true::false::r)) := by
  have ge := g.large
  obtain ⟨a,m,ma,z⟩ := rightComposite g.prime (by omega) (g.congruent 2 (by omega) (by omega))
    (by decide : ¬ Nat.Prime 9) (by decide) lo hi eq l (false::r)
  have a2 : a=2 := by
    have gt := m.below
    have dvd := m.divisor
    have all : ∀ i : Fin 8, 2 ≤ i.val → i.val+1 ∣ 9 → i.val=2 := by decide
    exact all ⟨a,by omega⟩ ma dvd
  rw [a2] at z
  exact z.plus (falseReset g roll (by decide : 1 ≤ 3) (by omega)
    (show 11=9-2+1+(2-1)+2 by decide) l r)

theorem earlyExit (limit : ℕ) :
    ∃ p, limit < p ∧ FirstNine p ∧
      ∀ (d u v : ℕ), 1 ≤ d → d < p → u+v+2=9 → ∀ l r : Bits,
        run machine (view (entry p d l (payload u v (false::r))))
          (retreatTime p 9 d 2 + gain (p-2) 11 3) =
            some (view (entry (p+9) 11 l (true::false::r))) := by
  obtain ⟨p,gt,g⟩ := bigGap 0 limit
  exact ⟨p,gt,firstNine g,fun _ _ _ lo hi eq l r =>
    iterate_sound (concreteReturn g lo hi eq.symm l r)⟩

end TM17.Cap
#print axioms TM17.Cap.boundedReturn
#print axioms TM17.Cap.concreteReturn
#print axioms TM17.Cap.earlyExit
