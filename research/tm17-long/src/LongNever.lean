import LongGuardTail
import LongBarrier
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-!
# A right rejection permanently excludes every subsequent standard pair

We close a family of contaminated tapes under transitions between
monitored checkpoints. The monitor also covers every intermediate
transition, including the internal B0 visits during trial division.
-/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Long
namespace Watch

def blockedAll : Permit := fun _ => False

def polluted (p q k z : ℕ) := pairZ p q [] (one k (zero z []))

theorem pad (p q k z : ℕ) : view (polluted p q k z)=view (polluted p q k 0) := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j =>
    cases j with
    | zero => rfl
    | succ j =>
      change (rep true q (rep false 1 (rep true k (zero z []))))[j]?.getD false=
        (rep true q (rep false 1 (rep true k (zero 0 []))))[j]?.getD false
      apply Bool.eq_iff_iff.mpr
      have hz : ∀ a, (zero z [])[a]?.getD false=false := allZero_zero z allZero_nil
      have h0 : ∀ a, (zero 0 [])[a]?.getD false=false := allZero_nil
      simp only [read_rep,hz,h0]

def Dirty (x : Config 17) : Prop :=
  ∃ p q k : ℕ, 1≤p ∧ 2≤q ∧ 1≤k ∧ x=view (polluted p q k 2)

theorem dirty {p q k : ℕ} (hp : 1≤p) (hq : 2≤q) (hk : 1≤k) (z : ℕ) :
    Dirty (view (polluted p q k z)) :=
  ⟨p,q,k,hp,hq,hk,(pad p q k z).trans (pad p q k 2).symm⟩

def Finish (x : Tape 17) : Prop :=
  (step table (view x)=none ∧ x.s≠1) ∨ Dirty (view x)

theorem advance {p q k : ℕ} (hp : 1≤p) (hq : 2≤q) (hk : 1≤k) :
    ∃ t y, 0<t ∧ Track blockedAll t (polluted p q k 2) y ∧ Finish y := by
  have safe : Safe blockedAll (polluted p q k 2) := by
    obtain ⟨r,rfl⟩ : ∃ r,k=r+1 := ⟨k-1,by omega⟩
    exact dirtySafe blockedAll _ _ _ _ _
  by_cases e : p=1
  · subst p
    have g : Track blockedAll 1 (polluted 1 q k 2) (terminal q (one k (zero 2 []))) :=
      Track.one safe (unitZ q _)
    exact ⟨1,_,by decide,g,.inl ⟨stops _ _,by simp [terminal]⟩⟩
  by_cases left : p.Prime
  · by_cases right : q.Prime
    · have a := exitZ blockedAll left right _ _ safe
      by_cases unit : k=1
      · subst k
        have b := tailOne blockedAll p (by omega : 1≤q) [] [false]
        exact ⟨_,_,by omega,a.plus b,.inl ⟨tailHalt _ _ _ _,by simp [tailStop,R]⟩⟩
      by_cases last : k.Prime
      · have b := tailPrime blockedAll left.two_le (by omega : 1≤q) last [] []
        refine ⟨_,_,?_,a.plus b,.inr ?_⟩
        · unfold tailPrimeTime;omega
        · exact dirty (by omega : 1≤p-1) (by omega : 2≤q+k+1) (by decide : 1≤2) 0
      · have b := tailComposite blockedAll hp (by omega : 1≤q)
          (by omega : 2≤k) last [] [false]
        refine ⟨_,_,?_,a.plus b,.inr ?_⟩
        · unfold tailCompositeTime;omega
        · exact dirty (by omega : 1≤p+q) (by omega : 2≤k) (by decide : 1≤1) 1
    · have a := rightZ blockedAll left hq right _ _ safe
      refine ⟨_,_,?_,a,.inr ?_⟩
      · unfold rightTime;omega
      · exact dirty (by omega : 1≤p-1) hq (by omega : 1≤k+1) 2
  · have a := leftPairZ blockedAll (by omega : 2≤p) left q _ _ safe
    refine ⟨_,_,?_,a,.inr ?_⟩
    · unfold leftTime;omega
    · exact dirty (by omega : 1≤p-1) (by omega : 2≤q+1) hk 2

theorem noPair (n : ℕ) {x : Config 17} (h : Dirty x) {i j : ℕ} (hi : 1≤i) :
    run table x n≠some (pair i j) := by
  induction n using Nat.strong_induction_on generalizing x with
  | ind n ih =>
    obtain ⟨p,q,k,hp,hq,hk,rfl⟩ := h
    obtain ⟨t,y,gt,g,done⟩ := advance hp hq hk
    intro visit
    by_cases early : n<t
    · exact g.allowed early hi visit
    rw [show n=t+(n-t) by omega,run_add,iterate_sound g.run,Option.bind_some] at visit
    rcases done with ⟨stop,ne⟩ | dirtyTape
    · cases h : n-t with
      | zero =>
        rw [h] at visit
        exact ne (congrArg Prod.fst (Option.some.inj visit))
      | succ r =>
        rw [h,Nat.add_comm r 1,run_add] at visit
        change (step table (view y)).bind _=some _ at visit
        rw [stop] at visit
        contradiction
    · exact ih (n-t) (by omega) dirtyTape visit

theorem power {x : Config 17} {t : ℕ} (h : run table x t=some x) (n : ℕ) :
    run table x (n*t)=some x := by
  induction n with
  | zero => simp [run]
  | succ n ih =>
    rw [Nat.succ_mul,run_add,ih,Option.bind_some,h]

end Watch

variable {p q i j : ℕ}

/-- Beginning at the malformed checkpoint, every individual later
configuration differs from every standard pair. -/
theorem carryNever (hp : 1≤p) (hq : 2≤q) (hi : 1≤i) (t : ℕ) :
    run table (carry p q) t ≠ some (pair i j) := by
  apply Watch.noPair t _ hi
  rw [←viewCarry hp q allZero_nil allZero_nil]
  exact Watch.dirty hp hq (by decide : 1≤1) 0

/-- A prime left input and a composite right input permanently remove
*all* subsequent standard pairs, regardless of sum and waiting time.
The initial pair at time zero is the only permitted occurrence. -/
theorem rightNever (hp : p.Prime) (hq : 2≤q) (bad : ¬q.Prime) (hi : 1≤i) :
    ¬reaches table (pair p q) (pair i j) := by
  have := hp.two_le
  have late (t : ℕ) (lo : rightTime p q≤t) : run table (pair p q) t≠some (pair i j) := by
    rw [show t=rightTime p q+(t-rightTime p q) by omega,run_add,
      rightComposite hp hq bad,Option.bind_some]
    exact carryNever (by omega) hq hi _
  rintro ⟨t,gt,visit⟩
  by_cases early : t<rightTime p q
  · let perm : Watch.Permit := fun y => y=pair p q
    have visible := viewPair (by omega : 1≤p) q allZero_nil allZero_nil
    have safe : Watch.Safe perm (pairZ p q [] []) := fun _ _ _ _ => visible
    have track := Watch.rightZ perm hp hq bad [] [] safe
    have start : run table (view (pairZ p q [] [])) t=some (pair i j) := by
      rwa [visible]
    have eq : pair i j=pair p q := track.allowed early hi start
    rw [eq] at visit
    have later := Watch.power visit (rightTime p q)
    exact late _ (Nat.le_mul_of_pos_right _ gt) (later.trans (congrArg some eq.symm))
  · exact late t (by omega) visit

theorem miss89 (i j : ℕ) (hi : 1≤i) :
    ¬reaches table (pair 89 9) (pair i j) :=
  rightNever (by decide) (by decide) (by decide) hi

end TM17.Long
#print axioms TM17.Long.Watch.advance
#print axioms TM17.Long.Watch.noPair
#print axioms TM17.Long.carryNever
#print axioms TM17.Long.rightNever
#print axioms TM17.Long.miss89
