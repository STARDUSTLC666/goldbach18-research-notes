import Tape68
import Mathlib.NumberTheory.PrimesCongruentOne

/-! A prime right input can force exact primality decisions along an
entire finite prefix of the left column. All reachability is positive
time. An intermediate occurrence of a different pair is allowed.
Adapted from the fixed-left criterion in R65 (Probe65 and Separate65). -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Column
variable {k p q a b n i j m : ℕ} {M : Machine k} {e z : Fin k} {x y w : Config k}

/-- No boot assumption and no uniform time bound. -/
structure Valid (M : Machine k) (e z : Fin k) : Prop where
  pairs : pairRules M e
  units : ∀ q, 2 ≤ q → reaches M (pair e 1 q) (output z (q+1))
  stops : ∀ n, step M (output z n)=none

def Gate (M : Machine k) (e : Fin k) (p q : ℕ) (P : Prop) : Prop :=
  (P → reaches M (pair e p q) (pair e (p+q) 2)) ∧
  (¬P → reaches M (pair e p q) (pair e (p-1) (q+1)))

lemma stopLast (h : step M y=none) (f : run M x i=some y) (g : run M x j=some w) :
    j ≤ i ∧ run M w (i-j)=some y := by
  have le : j ≤ i := by
    by_contra! lt
    rw [show j=i+(1+(j-i-1)) by omega,run_add,f] at g
    change run M y (1+(j-i-1))=some w at g
    rw [run_add] at g
    change (step M y).bind _=some w at g
    rw [h] at g
    contradiction
  rw [←Nat.add_sub_of_le le,run_add,g] at f
  exact ⟨le,f⟩

lemma index (h : output z i=output z j) : i=j := by
  have le {r s : ℕ} (u : output z r=output z s) : r ≤ s := by
    by_contra! gt
    have bit : (output z r).2 r=true := by apply decide_eq_true;omega
    have off : (output z s).2 r=false := by apply decide_eq_false;omega
    rw [u,off] at bit
    contradiction
  exact le_antisymm (le h) (le h.symm)

theorem lower (v : Valid M e z) (hp : 1 ≤ p) (hq : 2 ≤ q)
    (r : run M (pair e p q) i=some (output z n)) : p+q ≤ n := by
  induction i using Nat.strong_induction_on generalizing p q with
  | ind i ih =>
    rcases hp.eq_or_lt with eq|gt
    · subst p
      obtain ⟨j,_,g⟩ := v.units q hq
      have eq := le_antisymm (stopLast (v.stops _) r g).1 (stopLast (v.stops _) g r).1
      rw [eq] at g
      have := index (Option.some.inj (r.symm.trans g))
      omega
    have f := v.pairs p q gt hq
    by_cases both : p.Prime ∧ q.Prime
    · obtain ⟨t,pos,g⟩ := f.1 both
      obtain ⟨le,next⟩ := stopLast (v.stops _) r g
      have := ih (i-t) (by omega) (by omega) le_rfl next
      omega
    obtain ⟨t,pos,g⟩ := f.2 both
    obtain ⟨le,next⟩ := stopLast (v.stops _) r g
    have := ih (i-t) (by omega) (by omega) (by omega) next
    omega

lemma quiet (v : Valid M e z) (ha : 1 ≤ a) (hb : 2 ≤ b)
    (bad : ∀ i, 2 ≤ i → i ≤ a → ¬(a+b-i).Prime) :
    reaches M (pair e a b) (output z (a+b)) := by
  induction a generalizing b with
  | zero => omega
  | succ a ih =>
    by_cases h : a=0
    · subst a
      rw [show 0+1+b=b+1 by omega]
      exact v.units b hb
    have nb := bad (a+1) (by omega) le_rfl
    rw [show a+1+b-(a+1)=b by omega] at nb
    have stepDown := (v.pairs (a+1) b (by omega) hb).2 (fun u => nb u.2)
    have eq : a+(b+1)=a+1+b := by omega
    have last := ih (by omega) (by omega : 2 ≤ b+1)
      (by rw [eq];exact fun i hi hi' => bad i hi (by omega))
    rw [eq] at last
    exact stepDown.trans last

def Gap (m q : ℕ) : Prop := ∀ i, 1 ≤ i → i+2 ≤ m → ¬ (q+i).Prime

theorem column (v : Valid M e z) (hp : 2 ≤ p) (w : p ≤ m)
    (pr : q.Prime) (g : Gap m q) {P : Prop} (dec : Gate M e p q P) :
    P ↔ p.Prime := by
  have l := pr.two_le
  have endRow : reaches M (pair e (p-1) (q+1)) (output z (p+q)) := by
    rw [show p+q = p-1+(q+1) by omega]
    apply quiet v (by omega) (by omega)
    intro i hi hi' big
    exact g (p-i) (by omega) (by omega)
      (by rw [show q+(p-i)=p-1+(q+1)-i by omega];exact big)
  have exclusive :
      reaches M (pair e p q) (pair e (p+q) 2) →
      reaches M (pair e p q) (pair e (p-1) (q+1)) → False := by
    rintro ⟨_,_,g⟩ h
    obtain ⟨_,_,f⟩ := h.trans endRow
    have := lower v (by omega) le_rfl (stopLast (v.stops _) f g).2
    omega
  have moves := v.pairs p q hp pr.two_le
  constructor
  · intro t
    by_contra h
    exact exclusive (dec.1 t) (moves.2 fun u => h u.1)
  · intro u
    by_contra h
    exact exclusive (moves.1 ⟨u,pr⟩) (dec.2 h)

/-- A single arbitrarily large prime makes the whole prefix rigid. -/
theorem manyGaps (m N : ℕ) : ∃ q>N, q.Prime ∧ Gap m q := by
  obtain ⟨q,t,l,h⟩ := Nat.exists_prime_gt_modEq_one (N+m) (Nat.factorial_pos m).ne'
  refine ⟨q,by omega,t,?_⟩
  intro i hi cap bad
  have d : i+1 ∣ m.factorial := Nat.dvd_factorial (by omega) (by omega)
  have u := (Nat.modEq_iff_dvd' (by omega : 1 ≤ q)).mp h.symm
  have div : i+1 ∣ q+i := by
    rw [show q+i=i+1+(q-1) by omega]
    exact dvd_add dvd_rfl (d.trans u)
  rcases (Nat.dvd_prime bad).mp div with f|f <;> omega

end TM17.Column
#print axioms TM17.Column.lower
#print axioms TM17.Column.quiet
#print axioms TM17.Column.column
#print axioms TM17.Column.manyGaps
