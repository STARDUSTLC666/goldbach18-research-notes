import Clock
/-! Decode the first occurrence on the uninterrupted 16-state run.
The least-output induction uses the proof strategy from R96. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM16.Bridge
open ZeroStart S

def Least (n : ℕ) := BadEven n ∧ ∀ m, BadEven m → n ≤ m

theorem stopTime {x : Frame} {d t : ℕ} (a : Stops observe x d)
    (b : Stops observe x t) : d=t :=
  Nat.le_antisymm (stop_split a.choose_spec.1 b).1 (stop_split b.choose_spec.1 a).1

theorem firstBad (n t : ℕ) (big : 6 ≤ n) (ev : Even n) (stop : Stops observe (row n) t) :
    ∃ k, n ≤ k ∧ BadEven k ∧ (∀ m, n ≤ m → BadEven m → k ≤ m) ∧
      iter observe (row n) t=some (terminal k) ∧ k^2 ≤ 4*t + (n-2)^2 := by
  induction t using Nat.strongRecOn generalizing n with
  | ind t ih =>
    rcases visit n big ev with ⟨miss,d,h⟩|⟨pair,d,h⟩
    · have equal : d=t :=
        stopTime ⟨_,h,(observed _).mpr (failureSignal n big ev)⟩ stop
      subst d
      have lim := charge n t big (terminal n) (separate _ big) rfl h
      refine ⟨n,le_rfl,⟨by omega,ev,?_⟩,fun _ lo _ => lo,h,?_⟩
      · exact fun a b ha hb eq => miss ⟨a,b,ha,hb,eq⟩
      obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
      rw [Nat.add_sub_cancel]
      nlinarith
    have lim := charge n d big (row (n+2)) (distinct n big) rfl h
    obtain ⟨le,rest⟩ := stop_split h stop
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
    · have hit := followed h run
      rwa [Nat.add_sub_of_le le] at hit
    rw [Nat.add_sub_cancel] at time
    obtain ⟨a,rfl⟩ : ∃ a,n=a+2 := ⟨n-2,by omega⟩
    rw [Nat.add_sub_cancel]
    have eq := Nat.sub_add_cancel le
    nlinarith

theorem terminalWord (n k : ℕ) : word k (terminal n) ↔ k=n-3 := by
  unfold terminal
  rw [wordView]
  change (M=M ∧ ∃ t, false::false::block (n-3+1) [false,false]=
    false::false::true::t ∧ ones t=k) ↔ _
  unfold block
  rw [pad_s]
  simp only [List.cons.injEq, true_and, exists_eq_left', eq_self]
  rw [show ones (pad true (n-3) [false,false,false])=n-3 from countBlock _ _]
  exact eq_comm

theorem firstOutput {t : ℕ} (a : First t) :
    ∃ n, Least n ∧ trace t=some (terminal n) ∧ n^2+9044 ≤ 4*t := by
  have stop := (firstIff t).mp a
  obtain ⟨le,h⟩ := stop_split openRow stop
  obtain ⟨n,_,bad,minimal,path,lim⟩ := firstBad 12 _ (by decide) ⟨6,rfl⟩ h
  refine ⟨n,⟨bad,fun m bm => minimal m (small bm) bm⟩,?_,?_⟩
  · have run := followed openRow path
    rw [Nat.add_sub_of_le le] at run
    exact ((agrees t _).mp run).1
  norm_num at lim
  omega

/-- The block has k+1 B states. Its length plus two gives the least
counterexample. Subsequent occurrences are not used. -/
theorem decode {t k : ℕ} {x : Frame} (start : First t)
    (atTime : trace t=some x) (readout : word k x) :
    Least (k+3) ∧ (k+3)^2+9044 ≤ 4*t := by
  obtain ⟨n,a,e,h⟩ := firstOutput start
  rw [atTime] at e
  rw [Option.some.inj e] at readout
  have lo := small a.1
  have eq := (terminalWord n k).mp readout
  rw [show k+3=n by omega]
  exact ⟨a,h⟩
end TM16.Bridge
#print axioms TM16.Bridge.firstOutput
#print axioms TM16.Bridge.decode
