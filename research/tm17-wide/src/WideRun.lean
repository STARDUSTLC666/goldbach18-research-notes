import WidePair
import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.Data.Nat.Find
/-!
When p is prime but p−2 is composite, every composite on the right
produces three consecutive exact transitions between candidate inputs.
The tested right operand grows by two without external markers.
-/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Wide
open Cap (entry payload gate)
variable {p q k t n : ℕ}

structure Stable (p : ℕ) : Prop where
  large : 5≤p
  prime : p.Prime
  gap : ¬(p-2).Prime

theorem prevEven (hp : p.Prime) (big : 5≤p) : ¬(p-1).Prime := by
  have odd := (Nat.prime_def_lt'.mp hp).2 2 (by omega) (by omega)
  intro h
  exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)

/-- Three consecutive odd integers greater than three cannot all be prime. -/
theorem twin (hp : p.Prime) (big : 11≤p) (twin : (p-2).Prime) : Stable (p-2) := by
  have a := (Nat.prime_def_lt'.mp hp).2 3 (by omega) (by omega)
  have b := (Nat.prime_def_lt'.mp twin).2 3 (by omega) (by omega)
  refine ⟨by omega,twin,?_⟩
  intro f
  exact (Nat.prime_def_lt'.mp f).2 3 (by omega) (by omega) (by omega)

theorem cascade (st : Stable p) (hq : 2≤q) (bad : ¬q.Prime) :
    reaches machine (pair p q) (pair (p-2) (q+2)) ∧
    reaches machine (pair (p-2) (q+2)) (pair (p-1) (q+2)) ∧
    reaches machine (pair (p-1) (q+2)) (pair p (q+2)) := by
  have ge := st.large
  have a := rise (by omega : 2≤p-2) st.gap (q+2)
  have b := rise (by omega : 2≤p-1) (prevEven st.prime ge) (q+2)
  rw [show p-2+1=p-1 by omega] at a
  rw [show p-1+1=p by omega] at b
  exact ⟨back st.prime ge hq bad,a,b⟩

theorem shift (st : Stable p) (hq : 2≤q) (bad : ¬q.Prime) :
    reaches machine (pair p q) (pair p (q+2)) := by
  obtain ⟨a,b,c⟩ := cascade st hq bad
  exact (a.trans b).trans c

theorem many (st : Stable p) (hq : 2≤q) (bad : ∀ i<k, ¬(q+2*i).Prime) :
    ∃ t, k≤t ∧ run machine (pair p q) t=some (pair p (q+2*k)) := by
  induction k with
  | zero => exact ⟨0,by omega,by rw [Nat.mul_zero,Nat.add_zero];rfl⟩
  | succ k ih =>
    obtain ⟨u,hu,f⟩ := ih (fun i hi => bad i (by omega))
    obtain ⟨v,hv,g⟩ := shift st (show 2≤q+2*k by omega) (bad k (by omega))
    refine ⟨u+v,by omega,?_⟩
    rw [run_add,f,show q+2*(k+1)=q+2*k+2 by omega]
    exact g

def done (p q j : ℕ) : Tape 17 :=
  R 3 (zero j (false::one q (false::one p [false]))) [false]

theorem accept (hp : p.Prime) (hq : q.Prime) :
    reaches machine (pair p q) (view (done p q 0)) := by
  have ge := hp.two_le
  have hq2 := hq.two_le
  have f := Cap.passPrime control hp (by omega : 1≤p-1) (by omega)
    [] (payload 0 (q-2) [])
  have g := startRight (show q=0+(q-2)+2 by omega) p [] []
  have h := Cap.passPrime control hq (by omega : 1≤q-1) (by omega)
    (one p [false]) []
  exact ⟨_,by omega,iterate_sound ((f.plus g).plus h)⟩

theorem leave (p q j : ℕ) : Go machine (5*j) (done p q 0) (done p q j) := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [Nat.mul_succ]
    have h : Go machine 5 (done p q j) (done p q (j+1)) := by
      unfold done zero
      rw [rep_push,rep_push]
      rfl
    exact ih.plus h

theorem oddRun (st : Stable p) (hq : 3≤q) (odd : q%2=1) :
    ∃ k t, (q+2*k).Prime ∧ (∀ i<k, ¬(q+2*i).Prime) ∧ k<t ∧
    ∀ j, run machine (pair p q) (t+5*j)=some (view (done p (q+2*k) j)) := by
  have ex : ∃ k, (q+2*k).Prime := by
    obtain ⟨n,ge,h⟩ := Nat.exists_infinite_primes q
    have no := (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega)
    exact ⟨(n-q)/2,by rwa [show q+2*((n-q)/2)=n by omega]⟩
  let k := Nat.find ex
  have prime : (q+2*k).Prime := Nat.find_spec ex
  have prev : ∀ i<k, ¬(q+2*i).Prime := fun _ lt => Nat.find_min ex lt
  obtain ⟨u,hu,h⟩ := many st (show 2≤q by omega) prev
  obtain ⟨v,hv,g⟩ := accept st.prime prime
  refine ⟨k,u+v,prime,prev,by omega,fun j => ?_⟩
  rw [run_add,run_add,h,Option.bind_some,g]
  exact iterate_sound (leave _ _ j)

theorem evenRun (st : Stable p) (hq : 4≤q) (even : q%2=0) (k : ℕ) :
    ∃ t, k≤t ∧ run machine (pair p q) t=some (pair p (q+2*k)) := by
  refine many st (by omega) (fun i _ h => ?_)
  exact (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) (by omega)

theorem finiteRows (k : ℕ) :
    ∃ q, 3≤q ∧ q%2=1 ∧ (∀ i<k, ¬(q+2*i).Prime) ∧
    ∀ i, i≤k → ∃ t, i≤t ∧ run machine (pair 11 q) t=some (pair 11 (q+2*i)) := by
  let h := 2*k+4
  let q := h.factorial+3
  have pos := Nat.factorial_pos h
  have two := Nat.dvd_factorial (by omega : 0<2) (show 2≤h by unfold h;omega)
  have bad (i : ℕ) (hi : i<k) : ¬(q+2*i).Prime := by
    intro prime
    apply (Nat.prime_def_lt'.mp prime).2 (3+2*i) (by omega) (by unfold q;omega)
    rw [show q+2*i=h.factorial+(3+2*i) by unfold q;omega]
    exact Nat.dvd_add (Nat.dvd_factorial (by omega) (by unfold h;omega)) (dvd_refl _)
  have st : Stable 11 := ⟨by decide,by decide,by decide⟩
  have hq : 3≤q := by unfold q;omega
  exact ⟨q,hq,by unfold q;omega,bad,fun i hi =>
    many st (show 2≤q by omega) (fun j hj => bad j (by omega))⟩

end TM17.Wide
#print axioms TM17.Wide.cascade
#print axioms TM17.Wide.many
#print axioms TM17.Wide.leave
#print axioms TM17.Wide.oddRun
#print axioms TM17.Wide.evenRun
#print axioms TM17.Wide.finiteRows
