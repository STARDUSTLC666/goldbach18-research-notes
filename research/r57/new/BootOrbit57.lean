import BootResults57
import FlowPair56
/-! Exact times on successful tests. Synchronization rules out a later
visit to a rejected target, including on infinitely many real blank
inputs. This table is different from the designated 18-state machine. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
set_option maxRecDepth 8000
namespace Goldbach18.Port56.Wheel57
variable {p q : ℕ}

lemma timed (a : ℕ) (l r : Bits) (h : sieve (a+2)) :
    Go tm (3*a+1) (start a l r) (good a l r) := by
  cases a with
  | zero => rfl
  | succ n =>
    by_cases e : n=0
    · subst n; rfl
    unfold sieve at h
    exact (clear n l r (by omega) (by omega)).time (by omega)

theorem sync (hp : 2 ≤ p) (hq : 2 ≤ q) (x : sieve p) (y : sieve q) :
    run tm (pair 14 p q) (6*(p+q)+12) = some (pair 14 (p+q) 2) := by
  obtain ⟨a,rfl⟩ : ∃ a, p=a+2 := ⟨p-2,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b, q=b+2 := ⟨q-2,by omega⟩
  have u := beginTest rows a [false] (one (b+3) [false,false,false])
  have v := timed a [false] (one (b+3) [false,false,false]) x
  have w := beginTest rows b (one (a+3) [false,false]) [false,false]
  have z := timed b (one (a+3) [false,false]) [false,false] y
  have t := (((u.plus v).plus w).plus z).plus (combined rows (a+2) (b+2) [] [])
  have r : Go tm (6*(a+2+(b+2))+12)
      (pairTape 14 (a+2) (b+2) [false] [false,false])
      (pairTape 14 (a+2+(b+2)) 2 [false] []) := t.time (by omega)
  have s := iterate_sound r
  rwa [view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil)),
       view_pairTape (allZero_cons allZero_nil) allZero_nil] at s

theorem seek (p q : ℕ) (hp : 2 ≤ p) (hq : 2 ≤ q)
    (x : ∃ a, 2 ≤ a ∧ a ≤ p ∧ sieve a ∧ sieve (p+q-a)) :
    grows rows p q := by
  by_cases u : sieve p ∧ sieve q
  · exact (works.updates p q hp hq).1 u
  obtain ⟨a,lo,hi,f,g⟩ := x
  have l : a<p := by
    by_contra! z
    rw [show a=p by omega,show p+q-p=q by omega] at g
    exact u ⟨(show p=a by omega).symm ▸ f,g⟩
  have eq : p-1+(q+1)=p+q := by omega
  have r := seek (p-1) (q+1) (by omega) (by omega) ⟨a,lo,by omega,f,by rwa [eq]⟩
  unfold grows at r
  rw [eq] at r
  exact ((works.updates p q hp hq).2 u).trans r
termination_by p

theorem climb (p : ℕ) (hp : 2 ≤ p) (e : p%2=0) :
    reaches tm (pair 14 p 2) (pair 14 (p+2) 2) := by
  apply seek p 2 hp le_rfl
  by_cases h : p=2
  · exact ⟨2,le_rfl,h.ge,.inl rfl,by rw [h];decide⟩
  by_cases t : sieve (p+2-3)
  · exact ⟨3,by decide,by omega,.inr (.inl rfl),t⟩
  refine ⟨5,by decide,?_,by decide,?_⟩ <;> unfold sieve at * <;> omega

theorem fromBlank (n : ℕ) : reaches tm (blank 5) (pair 14 (2+2*n) 2) := by
  induction n with
  | zero => exact ⟨32,by decide,boots⟩
  | succ n ih =>
    rw [show 2+2*(n+1)=2+2*n+2 by omega]
    exact ih.trans (climb _ (by omega) (by omega))

lemma late {n t : ℕ} (g : run tm (blank 5) t=some (pair 14 (2+2*n) 2)) : n<t := by
  by_contra! h
  have a := Twin33.growth g 0 le_rfl (fun _ _ => rfl) _ (by omega : (0:ℤ)+t < ↑(2+2*n)+2+2)
  exact Bool.false_ne_true (a.symm.trans (Seed54.end_pair _ _ _).1)

theorem forever (n : ℕ) : run tm (blank 5) n ≠ none := by
  obtain ⟨t,_,g⟩ := fromBlank n
  have := late g
  intro u
  rw [show t=n+(t-n) by omega,run_add,u] at g
  contradiction

theorem unique : Function.Injective (run tm (blank 5)) := by
  classical
  have aux (i j : ℕ) (lt : i<j) (eq : run tm (blank 5) i=run tm (blank 5) j) : False := by
    obtain ⟨t,_,g⟩ := fromBlank j
    have hit : ∃ n, run tm (blank 5) n=some (pair 14 (2+2*j) 2) := ⟨t,g⟩
    have h := Nat.find_spec hit
    have := late h
    obtain ⟨d,u⟩ := Nat.exists_eq_add_of_le (by omega : j ≤ Nat.find hit)
    rw [u,run_add,←eq,← run_add] at h
    have := Nat.find_min' hit h
    omega
  intro i j e
  exact le_antisymm (le_of_not_gt (fun t => aux _ _ t e.symm)) (le_of_not_gt (fun t => aux _ _ t e))

theorem separate {a b : ℕ} (hp : 2 ≤ p) (hq : 2 ≤ q) (ha : 2 ≤ a) (hb : 2 ≤ b)
    (eq : p+q=a+b) (x : sieve p ∧ sieve q) (y : sieve a ∧ sieve b)
    (atStart : reaches tm (blank 5) (pair 14 p q)) :
    ¬reaches tm (pair 14 p q) (pair 14 a b) := by
  obtain ⟨t,_,h⟩ := atStart
  rintro ⟨n,hn,v⟩
  have g : run tm (blank 5) (t+(6*(p+q)+12)) =
      run tm (blank 5) (t+n+(6*(a+b)+12)) := by
    rw [run_add _ _ t,run_add _ _ (t+n),run_add _ _ t,h]
    change run tm (pair 14 p q) (6*(p+q)+12) =
      (run tm (pair 14 p q) n).bind (fun z => run tm z (6*(a+b)+12))
    rw [v]
    change run tm (pair 14 p q) (6*(p+q)+12) = run tm (pair 14 a b) (6*(a+b)+12)
    rw [sync hp hq x.1 x.2,sync ha hb y.1 y.2,eq]
  have := unique g
  omega

theorem onOrbit (i : ℕ) :
    ¬(25+30*i).Prime ∧ reaches tm (blank 5) (pair 14 (25+30*i) 3) ∧
    ¬drops rows (25+30*i) 3 := by
  have startAt := fromBlank (12+15*i)
  rw [show 2+2*(12+15*i)=26+30*i by omega] at startAt
  have p : drops rows (26+30*i) 2 :=
    pair_no (by omega) le_rfl (.inl ⟨by omega,by omega⟩)
  unfold drops at p
  rw [show 26+30*i-1=25+30*i by omega] at p
  have reached := startAt.trans p
  refine ⟨(repeatedMiss i).1,reached,?_⟩
  intro r
  unfold drops at r
  rw [show 25+30*i-1=24+30*i by omega] at r
  have q : drops rows (24+30*i) 4 :=
    pair_no (by omega) (by decide) (.inr ⟨le_rfl,by decide⟩)
  unfold drops at q
  rw [show 24+30*i-1=23+30*i by omega] at q
  exact separate (a:=23+30*i) (b:=5) (by omega) (by decide) (by omega) (by decide)
    (by omega) (by unfold sieve;omega) (by unfold sieve;omega) reached (r.trans q)
end Goldbach18.Port56.Wheel57
#print axioms Goldbach18.Port56.Wheel57.sync
#print axioms Goldbach18.Port56.Wheel57.fromBlank
#print axioms Goldbach18.Port56.Wheel57.forever
#print axioms Goldbach18.Port56.Wheel57.unique
#print axioms Goldbach18.Port56.Wheel57.onOrbit
