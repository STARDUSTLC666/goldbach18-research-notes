import RowClock
/-!
Decode the least even Goldbach counterexample from any terminal
configuration of the official 17-state machine. No counterexample is
assumed to exist. For each intermediate row only its first sweep
is charged to the running time.
-/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace TM17.RowClock
open ZeroStart ZeroStart.Glory

def Least (n : ℕ) := BadEven n ∧ ∀ m, BadEven m → n ≤ m

theorem stopTime {x : Whole} {d t : ℕ} (a : Stops f x d) (b : Stops f x t) : d=t := by
  have ad := a.choose_spec.1
  have bt := b.choose_spec.1
  exact Nat.le_antisymm (stop_split ad b).1 (stop_split bt a).1

theorem firstBad (n t : ℕ) (big : 8 ≤ n) (ev : Even n) (stop : Stops f (beginAt n) t) :
    ∃ k, n ≤ k ∧ BadEven k ∧ (∀ m, n ≤ m → BadEven m → k ≤ m) ∧
      iter f (beginAt n) t=some (failure k) ∧ k^2 ≤ 4*t + (n-2)^2 := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    rcases visit n big ev with ⟨miss,d,h⟩|⟨pair,d,h⟩
    · have equal : d=t := stopTime ⟨failure n,h,halted n⟩ stop
      subst d
      have lim := charge n t big (failure n) (by
        intro e
        have b : (2 : Fin 17)=14 := congrArg Prod.fst e
        exact (by decide : (2:Fin 17)≠14) b) (.inr rfl) h
      refine ⟨n,le_rfl,⟨by omega,ev,?_⟩,fun _ lo _ => lo,h,?_⟩
      · exact fun a b ha hb eq => miss ⟨a,b,ha,hb,eq⟩
      obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    have lim := charge n d big (beginAt (n+2)) (distinct n big) (.inl rfl) h
    obtain ⟨le,rest⟩ := stop_split (f:=f) h stop
    obtain ⟨k,lk,b,least,run,time⟩ :=
      ih (t-d) (by omega) (n+2) (by omega) (ev.add (by exact ⟨1,rfl⟩)) rest
    refine ⟨k,by omega,b,?_,?_,?_⟩
    · intro m l bm
      have ne : m≠n := by
        rintro rfl
        obtain ⟨a,b,ha,hb,w⟩ := pair
        exact bm.2.2 a b ha hb w
      obtain ⟨i,hi⟩ := ev
      obtain ⟨j,hj⟩ := bm.2.1
      exact least m (by omega) bm
    · have hit := followed (f:=f) h run
      rwa [Nat.add_sub_of_le le] at hit
    rw [Nat.add_sub_cancel] at time
    obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    have eq := Nat.sub_add_cancel le
    nlinarith

theorem leastHalt {t : ℕ} (stop : Stops f blank t) :
    ∃ n, Least n ∧ trace t=some (failure n) ∧ n^2 + 672 ≤ 4*t := by
  obtain ⟨le,h⟩ := stop_split (f:=f) openRow stop
  obtain ⟨n,_,bad,minimal,path,lim⟩ := firstBad 8 _ (by decide) ⟨4,rfl⟩ h
  refine ⟨n,⟨bad,?_⟩,?_,?_⟩
  · intro m bm
    have l := bm.1
    obtain ⟨k,hk⟩ := bm.2.1
    by_cases hi : 8 ≤ m
    · exact minimal m hi bm
    rcases (by omega : m=4 ∨ m=6) with rfl|rfl
    · exact (bm.2.2 2 2 (by decide) (by decide) rfl).elim
    exact (bm.2.2 3 3 (by decide) (by decide) rfl).elim
  · have a := followed (f:=f) openRow path
    rwa [Nat.add_sub_of_le le] at a
  norm_num at lim
  omega

end TM17.RowClock
#print axioms TM17.RowClock.firstBad
#print axioms TM17.RowClock.leastHalt
