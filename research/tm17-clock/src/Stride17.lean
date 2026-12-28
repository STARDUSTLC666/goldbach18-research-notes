import FoldClock
import FoldInterval
import RecoverStop
import Start17
/-!
# Use Recover17 only on one progression
The first two implications here require no reset hypothesis. To obtain
the public proposition we still need actual boots and resets and the
case where the least counterexample is 4 mod 6.
-/
set_option autoImplicit false
namespace TM17.Recover.Stride
open Fold (Least Before)
open Fold.Clock (Pays Handles)
open Rows (Bad Has PublicGoal)

def AtRow (slot : Slot) (s : Fin 17) (m : ℕ) (l r : Bits) :=
  ∃ t, run (table slot) (blank s) t=some (view (beginRow l r m))

private theorem mark (m : ℕ) (l r : Bits) :
    (view (beginRow l r m)).2 (.negSucc (m-2-2+1))=true := by
  let i := m-2-2+1
  change (rep false i (true::true::false::false::l))[i]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inr ⟨le_rfl,by rw [Nat.sub_self];rfl⟩)

theorem enoughTime {slot : Slot} {s : Fin 17} {n t : ℕ} {l r : Bits}
    (h : run (table slot) (blank s) t=some (view (beginRow l r n))) : n≤t+2 := by
  have := TM17.radius h _ (mark n l r)
  omega

theorem atBad {slot : Slot} {s : Fin 17} {n : ℕ} {l r : Bits}
    (bad : Bad n) (here : AtRow slot s n l r) :
    ∃ t, Rows.HaltAt (Label.number (table slot) s) (blank 0) t ∧ n≤t+2 := by
  obtain ⟨lo,_,miss⟩ := (Rows.badIff n).mp bad
  have no : ¬Protected n := by
    rintro ⟨p,q,a,b,e,_⟩
    exact miss ⟨p,q,a,b,e⟩
  obtain ⟨i,h⟩ := here
  obtain ⟨z,⟨j,path⟩,state,read⟩ := failRow slot l r lo no
  have t := enoughTime h
  refine ⟨i+j,(Label.halted _ _ _).mpr ⟨view z,?_,?_⟩,by omega⟩
  · rw [run_add,h,Option.bind_some]
    exact iterate_sound path
  obtain ⟨a,left,b,right⟩ := z
  dsimp only at state read
  subst a; subst b
  rfl

/-- This constraint concerns only actual successful exits on the chosen
progression. It permits arbitrary extra data outside the row and any
positive or zero reset time. No particular new pair of tails is imposed. -/
structure Lane (slot : Slot) (s : Fin 17) (base : ℕ) : Prop where
  lo : 4≤base
  hi : base≤8192
  boot : ∃ l r, AtRow slot s base l r
  reset : ∀ m, base≤m → m%6=base%6 → Before (m+1) →
    ∀ l r, AtRow slot s m l r →
    ∀ a b : ℕ, a.Prime → b.Prime → a+b=m →
      Run1 (table slot) (beginRow l r m) (report a b l r) →
        ∃ u x y, run (table slot) (view (report a b l r)) u=some (view (beginRow x y (m+6)))

theorem reach {slot : Slot} {s : Fin 17} {base : ℕ}
    (d : Lane slot s base) (even : base%2=0) (ok : base%6≠4)
    (n : ℕ) (lo : base≤n) (eq : n%6=base%6) (prev : Before n) :
    ∃ l r, AtRow slot s n l r := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    by_cases first : n=base
    · exact first.symm ▸ d.boot
    let m := n-6
    have lb : base≤m := by unfold m;omega
    have rem : m%6=base%6 := by unfold m;omega
    have less : m<n := by unfold m;omega
    have ev : m%2=0 := by omega
    obtain ⟨l,r,g⟩ := ih m less lb rem (fun i lt => prev i (by omega))
    have good : Has m := by
      by_contra h
      exact prev m less ((Rows.badIff m).mpr ⟨d.lo.trans lb,ev,h⟩)
    obtain ⟨a,b,pa,pb,add,move⟩ := (twoClasses slot l r ev (by omega)).mpr good
    obtain ⟨u,x,y,h⟩ := d.reset m lb rem (fun i lt => prev i (by omega))
      l r g a b pa pb add move
    obtain ⟨i,z⟩ := g
    obtain ⟨j,_,step⟩ := move.reaches
    rw [show m+6=n by unfold m;omega] at h
    refine ⟨x,y,i+(j+u),?_⟩
    rw [run_add,z,Option.bind_some,run_add,step,Option.bind_some,h]

theorem covers {slot : Slot} {s : Fin 17} {base : ℕ}
    (d : Lane slot s base) (even : base%2=0) (ok : base%6≠4) :
    Handles (fun n => n%6=base%6) (Label.number (table slot) s) := by
  intro n least mod
  have high : 8192≤n := Nat.le_of_not_lt fun h => Fold.shortRange h least.1
  have bf : Before n := fun i u e => Nat.not_le_of_gt u (least.2 i e)
  obtain ⟨_,_,a⟩ := reach d even ok n (d.hi.trans high) mod bf
  obtain ⟨t,h,l⟩ := atBad least.1 a
  exact ⟨t,h,by omega⟩

/-- Conditional use of distinct tables for the three residues. -/
theorem combine {q r : Slot} {s t : Fin 17} {a b : ℕ}
    (x : Lane q s a) (y : Lane r t b) (u : a%6=0) (v : b%6=2)
    {M : Machine 17} (z : Handles (fun n => n%6=4) M) : PublicGoal := by
  apply Fold.Clock.byLeast.mpr
  intro n l
  have even := ((Rows.badIff _).mp l.1).2.1
  rcases show n%6=0 ∨ n%6=2 ∨ n%6=4 by omega with h|h|h
  · exact ⟨_,covers x (by omega) (by omega) n l (h.trans u.symm)⟩
  · exact ⟨_,covers y (by omega) (by omega) n l (h.trans v.symm)⟩
  exact ⟨M,z n l h⟩

end TM17.Recover.Stride
#print axioms TM17.Recover.Stride.enoughTime
#print axioms TM17.Recover.Stride.atBad
#print axioms TM17.Recover.Stride.reach
#print axioms TM17.Recover.Stride.covers
#print axioms TM17.Recover.Stride.combine
