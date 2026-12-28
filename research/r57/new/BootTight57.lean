import BootProfile57
import BootResults57
/-! The seven-row table realizes the upper bound with two disjoint
phase cycles. Their combined size of five is also necessary. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Port56.Profile57
open Wheel57

def cycles (i : Fin 5) : Fin 5 :=
  if i=0 then 1 else if i=1 then 0 else if i=2 then 3 else if i=3 then 4 else 2

lemma toggle (n : ℕ) : wave cycles n 0 = (if n%2=0 then 0 else 1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wave,ih]
    split_ifs <;> first | rfl | omega

lemma trit (n : ℕ) : wave cycles n 2 = (if n%3=0 then 2 else if n%3=1 then 3 else 4) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [wave,ih]
    split_ifs <;> first | rfl | omega

lemma atTwoGrowth {n : ℕ} (h : 2 ≤ n) : grows rows 2 n ↔ sieve n := by
  have z := Wheel57.works.updates 2 n le_rfl h
  refine ⟨fun g => ?_,fun t => z.1 ⟨.inl rfl,t⟩⟩
  by_contra q
  exact Wheel57.works.progress.exclusive h ⟨g,z.2 (fun a => q a.2)⟩

def profile : Profile rows 5 where
  tag := cycles
  progress := Wheel57.works.progress
  depends i j hp hq eq := by
    have a := congrFun eq 0
    have b := congrFun eq 2
    rw [toggle,toggle] at a
    rw [trit,trit] at b
    have x : (i%2=0 ↔ j%2=0) := by split_ifs at a <;> omega
    have y : (i%3=0 ↔ j%3=0) := by split_ifs at b <;> omega
    rw [atTwoGrowth (by omega),atTwoGrowth (by omega)]
    unfold sieve
    omega

def possible (k n : ℕ) : Prop :=
  ∃ (f : Plug) (m : ℕ), m ≤ k ∧ Nonempty (Profile f m) ∧
    ∀ q, 2 ≤ q → q ≤ n → RightAtTwo f q

theorem achieved : possible 5 24 :=
  ⟨rows,5,le_rfl,⟨profile⟩,fun _ h b => (atTwo h).mpr (correct h (by omega))⟩

theorem sharp {k : ℕ} (lo : 5 ≤ k) (hi : k ≤ 7) :
    IsGreatest {n | possible k n} 24 := by
  constructor
  · exact ⟨rows,5,lo,⟨profile⟩,fun _ h b => (atTwo h).mpr (correct h (by omega))⟩
  rintro n ⟨_,_,l,⟨d⟩,ok⟩
  by_contra! h
  exact upper d (by omega) (fun q a b => ok q a (by omega))
    (ok _ (by decide) (by omega))

/-- With four states there must be a clash at 5/9, 4/7 or 6/7. -/
theorem four {k : ℕ} (h : k ≤ 4) (f : Fin k → Fin k) :
    wave f 2=wave f 6 ∨ wave f 1=wave f 4 ∨ wave f 3=wave f 4 := by
  by_cases w : wave f 2=wave f 6
  · exact .inl w
  right
  have b : ∃ x, wave f 2 x ≠ wave f 6 x := by
    by_contra! c
    exact w (funext c)
  obtain ⟨x,e⟩ := b
  obtain ⟨a,d,t,u,g⟩ := orbit h f x
  by_cases three : ∃ l, l ≤ 1 ∧ wave f l x=wave f (l+3) x
  · left
    obtain ⟨l,j,p⟩ := three
    let z := wave f l x
    have cyc : wave f 0 z=wave f (0+3) z := by
      unfold z
      rw [←add,←add]
      exact p
    have dist : ∀ i j, i < j → j < 3 → wave f i z ≠ wave f j z := by
      intro i j ij hj h0
      unfold z at h0
      rw [←add,←add,show l+j=l+i+(j-i) by omega] at h0
      have v : j-i ∣ 4 := by
        have s : j-i=1 ∨ j-i=2 := by omega
        rcases s with s|s <;> rw [s] <;> decide
      exact e (move h0 (by omega : l+i ≤ 2) v)
    exact span (show k ≤ 3+1 by omega) (show 1 ≤ 1 from le_rfl)
      (fun i a b => show i ∣ 3 by rw [show i=1 by omega]; decide) cyc (by decide) dist
  right
  have dist : ∀ i j, i < j → j < 4 → wave f i x ≠ wave f j x := by
    intro i j ij hj eq
    rw [show j=i+(j-i) by omega] at eq
    by_cases r : j-i=3
    · rw [r] at eq
      exact three ⟨i,by omega,eq⟩
    have v : j-i ∣ 4 := by
      have s : j-i=1 ∨ j-i=2 := by omega
      rcases s with s|s <;> rw [s] <;> decide
    exact e (move eq (by omega : i ≤ 2) v)
  have large : 2 < a := by
    by_contra! l
    by_cases r : d=3
    · subst d
      exact three ⟨a,by omega,g⟩
    have hi : d ≤ 4 := by omega
    have v : d ∣ 4 := by interval_cases d <;> first | decide | contradiction
    exact e (move g l v)
  rw [show a=3 by omega,show d=1 by omega] at g
  funext y
  obtain ⟨i,j,s,b,m⟩ := bump (show k < 5 by omega)
    (fun i => if i.val < 4 then wave f i.val x else y)
  change (if i < 4 then wave f i x else y) = (if j < 4 then wave f j x else y) at m
  rw [ite_eq_left (by omega)] at m
  split_ifs at m with r
  · exact (dist i j s r m).elim
  rw [←m,←add,←add]
  exact move g (by omega) (show 1 ∣ 1 by decide)

theorem needFive {k : ℕ} {f : Plug} (d : Profile f k)
    (ok : ∀ q, 2 ≤ q → q ≤ 9 → RightAtTwo f q) : 5 ≤ k := by
  by_contra! h
  rcases four (show k ≤ 4 by omega) d.tag with e|e|e
  · exact clash d (by decide) (by decide) e (by decide +kernel) (by decide +kernel)
      (ok _ (by decide) (by decide)) (ok _ (by decide) (by decide))
  · exact clash d (by decide) (by decide) e.symm (by decide +kernel) (by decide +kernel)
      (ok _ (by decide) (by decide)) (ok _ (by decide) (by decide))
  exact clash d (by decide) (by decide) e.symm (by decide +kernel) (by decide +kernel)
      (ok _ (by decide) (by decide)) (ok _ (by decide) (by decide))

theorem least : IsLeast {k | possible k 24} 5 := by
  refine ⟨achieved,?_⟩
  rintro k ⟨_,_,l,⟨d⟩,ok⟩
  exact le_trans (needFive d (fun q a b => ok q a (by omega))) l
end Goldbach18.Port56.Profile57
#print axioms Goldbach18.Port56.Profile57.atTwoGrowth
#print axioms Goldbach18.Port56.Profile57.sharp
#print axioms Goldbach18.Port56.Profile57.least

namespace Goldbach18.Port56.Wheel57
def witness : Tape 18 := R 6 [true] [true,true]
def face (t : Tape 18) := (t.left,t.here,t.right)

theorem erased : ∀ i : Fin 24, (iterate tm witness i.val).map face ≠
    some ([true,true],true,[]) := by
  decide +kernel

theorem noReader {k : ℕ} : IsEmpty (Reader rows k) := by
  constructor
  intro d
  have t := d.read d.first [true] [true]
  rw [d.firstAt] at t
  obtain ⟨n,g⟩ := t
  have stop : ∀ m, iterate tm witness (24+m)=none := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      change (iterate tm witness (24+m)).bind (finiteStep tm)=none
      rw [ih]
      rfl
  change iterate tm witness n = some _ at g
  by_cases h : n < 24
  · have u := erased ⟨n,h⟩
    exact u (congrArg (Option.map face) g)
  rw [show n=24+(n-24) by omega,stop] at g
  contradiction
end Goldbach18.Port56.Wheel57
#print axioms Goldbach18.Port56.Wheel57.noReader
