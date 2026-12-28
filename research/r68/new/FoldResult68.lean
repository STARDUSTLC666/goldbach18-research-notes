import Fold68
/-! An exact description of the partial solution, including every
off-trajectory pair and its largest consecutive square. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 13000
namespace Goldbach18.Fold68
open Port56
variable {p q : ℕ}

def pass (p : ℕ) := p=2 ∨ p%2=1

lemma pass_iff (hp : 2≤p) : accept false p ↔ pass p := by
  simp only [accept,pass,mode,Bool.false_eq_true,ite_false]
  omega

lemma timed (a : ℕ) (l r : Bits) (h : accept false (a+2)) :
    Go (engine false) (a+1) (start a l r) (good a l r) :=
  (travels false a l r).plus (Go.stepR ((edge false a).1 h) (one (a+3) (false::l)) r)

lemma sync (hp : 2≤p) (hq : 2≤q) (x : accept false p) (y : accept false q) :
    run (engine false) (pair 14 p q) (4*(p+q)+20)=some (pair 14 (p+q) 2) := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+2 := ⟨q-2,by omega⟩
  have u := beginTest (filterRows false) a [false] (one (b+3) [false,false,false])
  have v := timed a [false] (one (b+3) [false,false,false]) x
  have w := beginTest (filterRows false) b (one (a+3) [false,false]) [false,false]
  have z := timed b (one (a+3) [false,false]) [false,false] y
  have t := (((u.plus v).plus w).plus z).plus (combined (filterRows false) (a+2) (b+2) [] [])
  have r : Go (engine false) (4*(a+2+(b+2))+20)
      (pairTape 14 (a+2) (b+2) [false] [false,false])
      (pairTape 14 (a+2+(b+2)) 2 [false] []) := t.time (by omega)
  have s := iterate_sound r
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
       view_pairTape (allZero_cons allZero_nil) allZero_nil] at s

lemma uniform : Uniform (filterRows false) (fun a b => accept false a ∧ accept false b)
    (fun n => 4*n+20) where
  pos := by intros; omega
  hit := fun _ _ hp hq w => sync hp hq w.1 w.2
  miss := fun _ _ hp hq => ((works false).updates _ _ hp hq).2

variable (k : ℕ) [NeZero k] (h : k=14 ∨ k=17)
include h

theorem transport {m : ℕ} {x y : Config 18} (a : run (engine false) x m=some y) :
    run (tm k) (push (fold k) x) m=some (push (fold k) y) := by
  rw [run_map (matchesTable k h).1,a]; rfl

theorem launch : run (tm k) (blank 0) 32=some (pair 10 2 2) := by
  obtain ⟨_,_,s,i,_⟩ := matchesTable k h
  rw [←s,←i]
  exact transport k h (boots false)

theorem boundary (q : ℕ) : run (tm k) (pair 10 1 q) 6=some (output 13 (q+1)) := by
  obtain ⟨_,_,_,i,z,_⟩ := matchesTable k h
  rw [←i,←z]
  exact transport k h (unit (filterRows false) q)

theorem halt (n : ℕ) : step (tm k) (output 13 n)=none :=
  output_halt (matchesTable k h).2.2.2.2.2.2 n

theorem primes (hp : p.Prime) (hq : q.Prime) :
    run (tm k) (pair 10 p q) (4*(p+q)+20)=some (pair 10 (p+q) 2) := by
  obtain ⟨_,_,_,i,_⟩ := matchesTable k h
  rw [←i]
  exact transport k h (sync hp.two_le hq.two_le (allows false hp) (allows false hq))

theorem exactDrop (hp : 2≤p) (hq : 2≤q) :
    reaches (tm k) (pair 10 p q) (pair 10 (p-1) (q+1)) ↔ ¬(pass p ∧ pass q) := by
  obtain ⟨f,r,_,i,_⟩ := matchesTable k h
  rw [←pass_iff hp,←pass_iff hq,←i]
  exact (reflect f 14 r (pair 14 p q) (p-1) (q+1)).trans (uniform.exactDrop hp hq)

def Correct (k : ℕ) [NeZero k] (p q : ℕ) : Prop :=
  (p.Prime ∧ q.Prime → reaches (tm k) (pair 10 p q) (pair 10 (p+q) 2)) ∧
  (¬(p.Prime ∧ q.Prime) → reaches (tm k) (pair 10 p q) (pair 10 (p-1) (q+1)))

theorem failures (hp : 2≤p) (hq : 2≤q) :
    ¬Correct k p q ↔ pass p ∧ pass q ∧ ¬(p.Prime ∧ q.Prime) := by
  have g : p.Prime ∧ q.Prime → reaches (tm k) (pair 10 p q) (pair 10 (p+q) 2) :=
    fun t => ⟨_,by omega,primes k h t.1 t.2⟩
  rw [Correct,exactDrop k h hp hq]
  constructor
  · intro f
    have a : pass p ∧ pass q := by
      by_contra n
      exact f ⟨g,fun _ => n⟩
    exact ⟨a.1,a.2,fun b => f ⟨g,fun u => False.elim (u b)⟩⟩
  rintro ⟨x,y,z⟩ r
  exact r.2 z ⟨x,y⟩

def Window (k : ℕ) [NeZero k] (n : ℕ) :=
  ∀ p q, 2≤p → 2≤q → p≤n → q≤n → Correct k p q

theorem sharp (n : ℕ) : Window k n ↔ n≤8 := by
  have bad := (failures k h (p:=2) (q:=9) le_rfl (by decide)).mpr
    (by unfold pass; decide +kernel)
  constructor
  · intro v
    by_contra! a
    exact bad (v 2 9 le_rfl (by decide) (by omega) (by omega))
  intro a p q hp hq b c
  have d : ∀ t : ℕ, 2≤t → t≤8 → pass t → t.Prime := by
    intro t m r
    interval_cases t <;> unfold pass <;> decide +kernel
  by_contra f
  obtain ⟨u,v,w⟩ := (failures k h hp hq).mp f
  exact w ⟨d p hp (by omega) u,d q hq (by omega) v⟩

end Goldbach18.Fold68
#print axioms Goldbach18.Fold68.sync
#print axioms Goldbach18.Fold68.launch
#print axioms Goldbach18.Fold68.boundary
#print axioms Goldbach18.Fold68.halt
#print axioms Goldbach18.Fold68.primes
#print axioms Goldbach18.Fold68.exactDrop
#print axioms Goldbach18.Fold68.failures
#print axioms Goldbach18.Fold68.sharp
