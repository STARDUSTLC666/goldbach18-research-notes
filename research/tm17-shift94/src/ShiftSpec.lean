import ShiftRow
/-! Unbounded row growth is incompatible with a repeated
head-relative configuration. The initial tape may have an arbitrary
finite list of symbols to the left of the two guard bits. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
set_option maxRecDepth 6300
namespace TM17.Shift
open Repeat (inside repeatAt)

def seed (l : Bits) := view (point 3 3 l [])
def row (n : ℕ) (l : Bits) := view (base n l [])

theorem padding (n : ℕ) (l : Bits) :
    view (base n l (more [])) = row n l := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc _ => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (one 3 [false,false,false])[j]?.getD false =
        (one 3 [false])[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      rw [read_rep,read_rep]
      have a := allZero_zero 3 allZero_nil (j-3)
      have b := allZero_zero 1 allZero_nil (j-3)
      change [false,false,false][j-3]?.getD false=false at a
      change [false][j-3]?.getD false=false at b
      rw [a,b]

theorem span (n : ℕ) (hn : 6≤n) (l : Bits) :
    ∃ u v, (row n l).2 u=true ∧ (row n l).2 v=true ∧ v-u=(n:ℤ)+3 := by
  refine ⟨.negSucc (n-1),3,?_,rfl,by omega⟩
  change (zero (n-3-1) (true::false::true::true::l))[n-1]?.getD false=true
  rw [read_rep]
  right
  refine ⟨by omega,?_⟩
  rw [show n-1-(n-3-1)=3 by omega]
  rfl

theorem support (l : Bits) : inside (seed l) (l.length+6) 3 := by
  intro i hi
  have pos (s : ℕ) (small : s≤3) : -((l.length+6 : ℕ) : ℤ)≤(s:ℤ) ∧ (s:ℤ)≤((3:ℕ):ℤ) := by omega
  cases i with
  | ofNat j =>
    cases j with
    | zero => exact pos 0 (by omega)
    | succ j =>
      change (one 3 [false])[j]?.getD false=true at hi
      rw [read_rep] at hi
      have z : [false][j-3]?.getD false=false := allZero_zero 1 allZero_nil (j-3)
      rw [z] at hi
      simp at hi
      exact pos (j+1) (by omega)
  | negSucc j =>
    let b := false::false::true::false::true::true::l
    change b[j]?.getD false=true at hi
    have len : b.length=l.length+6 := by simp [b]
    by_cases lt : j<b.length
    · omega
    rw [List.getElem?_eq_none (by omega : b.length≤j)] at hi
    contradiction

theorem arrive (l : Bits) (i : ℕ) (prev : ∀ j<i, Gold (6+2*j)) :
    ∃ t, run table (seed l) t = some (row (6+2*i) l) := by
  induction i with
  | zero => exact ⟨0,rfl⟩
  | succ i ih =>
    obtain ⟨t,g⟩ := ih (fun j h => prev j (by omega))
    have step := (advance (by omega : 6≤6+2*i) (by omega) (prev i (by omega)) l []).reaches
    rw [padding] at step
    obtain ⟨u,_,a⟩ := step
    refine ⟨t+u,?_⟩
    rw [run_add,g,Option.bind_some,a,show 6+2*(i+1)=6+2*i+2 by omega]
    rfl

theorem bound (l : Bits) {i j : ℕ} (lt : i<j) (rep : run table (seed l) i=run table (seed l) j) :
    ∃ n, bad n ∧ n≤2*j+l.length+4 := by
  by_contra no
  let k := j+l.length/2
  have prev (u : ℕ) (h : u<k) : Gold (6+2*u) := by
    by_contra miss
    exact no ⟨6+2*u,⟨by omega,by omega,miss⟩,by unfold k at h;omega⟩
  obtain ⟨_,g⟩ := arrive l k prev
  obtain ⟨_,_,a,b,h⟩ := span (6+2*k) (by omega) l
  have := Repeat.speed (support l) lt rep g a b
  unfold k at h
  omega

theorem exhaustive (l : Bits) (none : ¬∃ t, repeatAt table (seed l) t) : goldbach := by
  have full (i : ℕ) : Gold (6+2*i) := by
    induction i using Nat.strong_induction_on with
    | ind i ih =>
      obtain ⟨_,g⟩ := arrive l i ih
      by_contra miss
      exact none ((failed (by omega : 6≤6+2*i) (by omega) miss l []).repeat g)
  intro n hn he
  by_cases e : n=4
  · exact ⟨2,2,by omega,Nat.prime_two,Nat.prime_two⟩
  have g := full ((n-6)/2)
  rwa [show 6+2*((n-6)/2)=n by omega] at g

theorem repeating (l : Bits) :
    (∃ t, repeatAt table (seed l) t) ↔ ∃ n, bad n := by
  constructor
  · rintro ⟨t,i,lt,_,a,b⟩
    obtain ⟨n,h,_⟩ := bound l lt (a.trans b.symm)
    exact ⟨n,h⟩
  rintro ⟨n,h,e,miss⟩
  by_contra no
  exact miss (exhaustive l no n h e)

theorem criterion (l : Bits) : Function.Injective (run table (seed l)) ↔ goldbach := by
  constructor
  · intro inj
    apply exhaustive l
    rintro ⟨j,i,lt,_,a,b⟩
    exact (Nat.ne_of_lt lt) (inj (a.trans b.symm))
  intro g i j e
  rcases lt_trichotomy i j with h|h|h
  · obtain ⟨n,⟨a,b,c⟩,_⟩ := bound l h e
    exact (c (g n a b)).elim
  · exact h
  obtain ⟨n,⟨a,b,c⟩,_⟩ := bound l h e.symm
  exact (c (g n a b)).elim
end TM17.Shift
#print axioms TM17.Shift.arrive
#print axioms TM17.Shift.repeating
#print axioms TM17.Shift.criterion
