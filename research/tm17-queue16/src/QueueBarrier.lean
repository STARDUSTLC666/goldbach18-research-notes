import QueueSpec
import Mathlib.Data.Fintype.Card
/-! The initial stream cannot be supplied by an ultimately periodic
source or by deterministic output from a fixed finite state space.
This does not obstruct generation by unbounded tape computation. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Queue

theorem noPeriod (p startAt : ℕ) (hp : 0<p) :
    ∃ i, startAt≤i ∧ bit i=true ∧ bit (i+p)=false := by
  let k := p+startAt
  have bound := baseLarge k
  have big : p≤k ∧ startAt≤k := by unfold k;omega
  refine ⟨base k+1,by omega,marked k,?_⟩
  rw [Nat.add_assoc]
  have q := marks k (1+p) (by unfold target;omega)
  have neg : bit (base k+(1+p))≠true := by
    rw [ne_eq,q]
    unfold target
    omega
  exact Bool.eq_false_iff.mpr neg

theorem finiteRepeat {α : Type} [Fintype α] (q : ℕ → α) :
    ∃ i j, i<j ∧ q i=q j := by
  by_contra! no
  let f : Fin (Fintype.card α+1) → α := fun i => q i.val
  have inj : Function.Injective f := by
    intro i j e
    apply Fin.ext
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact False.elim (no _ _ h e)
    · exact h
    exact False.elim (no _ _ h e.symm)
  have le := Fintype.card_le_of_injective f inj
  rw [Fintype.card_fin] at le
  omega

theorem noFiniteSource {α : Type} [Fintype α] (q : ℕ → α) (next : α → α)
    (emit : α → Bool) (startAt : ℕ) (stableStep : ∀ i≥startAt, q (i+1)=next (q i)) :
    ¬∀ i≥startAt, emit (q i)=bit i := by
  intro agrees
  obtain ⟨i,j,h,eq⟩ := finiteRepeat (fun a => q (startAt+a))
  have shift (k : ℕ) : q (startAt+i+k)=q (startAt+j+k) := by
    induction k with
    | zero => exact eq
    | succ k ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc (startAt+j),
        stableStep _ (by omega),stableStep (startAt+j+k) (by omega),ih]
  obtain ⟨m,ge,a,b⟩ := noPeriod (j-i) (startAt+i) (by omega)
  have same : q m=q (m+(j-i)) := by
    have r := shift (m-(startAt+i))
    rw [show startAt+i+(m-(startAt+i))=m by omega,
        show startAt+j+(m-(startAt+i))=m+(j-i) by omega] at r
    exact r
  rw [←agrees _ (by omega),same,agrees _ (by omega),b] at a
  contradiction

theorem countZeros (n : ℕ) (w : Bits) : (zero n w).count true=w.count true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (false::zero n w).count true=_
    rw [List.count_cons,ih]
    rfl

theorem frameCount (n : ℕ) (w : Bits) : (frame n w).count true=w.count true+5 := by
  change (false::true::false::zero (n-4)
    (true::false::true::true::true::false::w)).count true=_
  simp only [List.count_cons,countZeros]
  simp

theorem totalCount (k : ℕ) : (feed (batches k) []).count true=5*k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    rw [batches,feedJoin,feedEnd,List.count_append,ih,feed,feed,frameCount,List.count_nil]
    omega

end TM17.Queue
#print axioms TM17.Queue.noFiniteSource
#print axioms TM17.Queue.totalCount

