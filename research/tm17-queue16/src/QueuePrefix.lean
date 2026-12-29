import QueueBarrier
/-! Sharp finite bounds on autonomous, one-symbol-per-step writers.
These results concern the exact stream and forbid neither revisits
to tape cells nor alternative encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace TM17.Queue.Writer

/-- An autonomous finite-state output stream. No input, no work tape. -/
def Prints {α : Type} (q : ℕ → α) (next : α → α) (emit : α → Bool) (n : ℕ) :=
  (∀ i, q (i+1)=next (q i)) ∧ ∀ i<n, emit (q i)=bit i

def limit (k : ℕ) := base k+2

theorem close (k i : ℕ) (hi : i<limit k) :
    ∃ a, a<max 3 (2*k) ∧ bit (i+a)=true := by
  induction k with
  | zero =>
    change i<2 at hi
    refine ⟨1-i,by omega,?_⟩
    rw [show i+(1-i)=base 0+1 by change i+(1-i)=0+1; omega]
    exact marked _
  | succ k ih =>
    by_cases small : i<limit k
    · obtain ⟨a,b,c⟩ := ih small
      exact ⟨a,by omega,c⟩
    have bn : 4≤target k := by unfold target;omega
    have m (j : ℕ) (l : i≤base k+j) (u : base k+j<i+max 3 (2*(k+1)))
        (e : bit (base k+j)=true) :
        ∃ a, a<max 3 (2*(k+1)) ∧ bit (i+a)=true := by
      refine ⟨base k+j-i,by omega,?_⟩
      rwa [show i+(base k+j-i)=base k+j by omega]
    unfold limit at small hi
    rw [baseStep] at hi
    by_cases h : i≤base k+(target k-1)
    · apply m (target k-1) h (by unfold target at *;omega)
      exact (marks _ _ (by omega)).mpr (.inr (.inl rfl))
    by_cases u : i≤base k+(target k+1)
    · apply m (target k+1) u (by omega)
      exact (marks _ _ (by omega)).mpr (.inr (.inr ⟨le_rfl,by omega⟩))
    by_cases v : i≤base k+(target k+3)
    · apply m (target k+3) v (by omega)
      exact (marks _ _ (by omega)).mpr (.inr (.inr ⟨by omega,le_rfl⟩))
    apply m (target k+6) (by omega) (by omega)
    have z := marked (k+1)
    rwa [baseStep,show base k+target k+5+1=base k+(target k+6) by omega] at z

theorem gap (k a : ℕ) (h : a≤2*k) : bit (limit k+a)=false := by
  unfold limit
  rw [Nat.add_assoc]
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,marks _ _ (by unfold target;omega)]
  unfold target
  omega

theorem endGap (k : ℕ) : bit (limit k+(2*k+1))=true := by
  unfold limit
  rw [Nat.add_assoc,marks _ _ (by unfold target;omega)]
  exact .inr (.inl (by unfold target;omega))

variable {α : Type} {q : ℕ → α} {next : α → α} {emit : α → Bool} {k n : ℕ}

theorem copy (p : Prints q next emit n) {i j : ℕ} (e : q i=q j) (a : ℕ)
    (u : i+a<n) (v : j+a<n) : bit (i+a)=bit (j+a) := by
  have shift (d : ℕ) : q (i+d)=q (j+d) := by
    induction d with
    | zero => exact e
    | succ d ih => rw [←Nat.add_assoc,←Nat.add_assoc j,p.1,p.1,ih]
  rw [←p.2 _ u,←p.2 _ v,shift]

theorem separated (p : Prints q next emit n) (hk : 2≤k) {i j : ℕ}
    (lt : i<j) (lo : i<limit k) (hi : j≤limit k+1)
    (len : max j (limit k)+2*k≤n) : q i≠q j := by
  intro e
  let d := limit k-j
  have a : i+d<limit k := by unfold d;omega
  obtain ⟨b,u,w⟩ := close k _ a
  have f := copy p e (d+b) (by unfold d;omega) (by unfold d;omega)
  rw [←Nat.add_assoc,w,show j+(d+b)=limit k+(j+d+b-limit k) by unfold d;omega,
    gap _ _ (by unfold d;omega)] at f
  contradiction

theorem lower [Fintype α] (p : Prints q next emit n) (hk : 2≤k)
    (len : limit k+2*k≤n) : limit k+1≤Fintype.card α := by
  have inj : Function.Injective (fun i : Fin (limit k+1) => q i.val) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (separated p hk h (by omega) (by omega) (by omega) e).elim
    · exact Fin.ext h
    exact (separated p hk h (by omega) (by omega) (by omega) e.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem full [Fintype α] (p : Prints q next emit n) (hk : 2≤k)
    (len : limit k+2*k+2≤n) : limit k+2≤Fintype.card α := by
  have sep (i j : Fin (limit k+2)) (lt : i.val<j.val) : q i.val≠q j.val := by
    by_cases h : i.val<limit k
    · exact separated p hk lt h (by omega) (by omega)
    intro e
    have g := copy p e (2*k) (by omega) (by omega)
    rw [show i.val=limit k by omega,gap k _ le_rfl,
      show j.val+2*k=limit k+(2*k+1) by omega,endGap] at g
    contradiction
  have inj : Function.Injective (fun i : Fin (limit k+2) => q i.val) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (sep i j h e).elim
    · exact Fin.ext h
    exact (sep j i h e.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def Can (s n : ℕ) := ∃ q : ℕ → Fin s, ∃ next emit, Prints q next emit n

theorem repeatTail (s a n : ℕ) (ha : a<s) (len : n+a≤s+s)
    (word : ∀ i, s+i<n → bit (s+i)=bit (a+i)) : Can s n := by
  let step : Fin s → Fin s := fun j =>
    if h : j.val+1<s then ⟨j.val+1,h⟩ else ⟨a,ha⟩
  let path (t : ℕ) : Fin s := Nat.rec (motive:=fun _ => Fin s)
    ⟨0,by omega⟩ (fun _ j => step j) t
  have go (i : ℕ) : (path (i+1)).val =
      if (path i).val+1<s then (path i).val+1 else a := by
    change (step (path i)).val=_
    unfold step
    split <;> rfl
  have early (i : ℕ) (h : i<s) : (path i).val=i := by
    induction i with
    | zero => rfl
    | succ i ih => rw [go,ih (by omega),ite_eq_left h]
  have late (i : ℕ) (h : a+i<s) : (path (s+i)).val=a+i := by
    induction i with
    | zero =>
      change (path s).val=a
      have a1 : path s=path (s-1+1) := congrArg path (show s=s-1+1 by omega)
      rw [a1,go,early _ (by omega),ite_eq_right (by omega)]
    | succ i ih =>
      rw [←Nat.add_assoc,go,ih (by omega),ite_eq_left (by omega),Nat.add_assoc]
  refine ⟨path,step,fun j => bit j.val,fun _ => rfl,?_⟩
  intro i hi
  change bit (path i).val=bit i
  by_cases h : i<s
  · rw [early i h]
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  rw [late _ (by omega),word d hi]

theorem attainable (k : ℕ) (hk : 2≤k) : Can (limit k+2) (base (k+1)) := by
  obtain ⟨u,rfl⟩ : ∃ u,k=u+1 := ⟨k-1,by omega⟩
  apply repeatTail _ (base u+2)
  · unfold limit
    rw [baseStep];omega
  · unfold limit
    rw [baseStep,baseStep]
    unfold target
    omega
  intro i hi
  unfold limit at hi ⊢
  rw [baseStep (u+1)] at hi
  rw [show base (u+1)+2+2+i=base (u+1)+(4+i) by omega,
    show base u+2+i=base u+(2+i) by omega]
  apply Bool.eq_iff_iff.mpr
  rw [marks _ _ (by unfold target at *;omega),marks _ _ (by unfold target at *;omega)]
  unfold target
  omega

theorem exactStates (k : ℕ) (hk : 2≤k) :
    Can (base k+4) (base (k+1)) ∧ ∀ s, Can s (base (k+1)) → base k+4≤s := by
  refine ⟨attainable k hk,?_⟩
  rintro s ⟨q,next,emit,p⟩
  have v := full p hk (by unfold limit;rw [baseStep];unfold target;omega)
  rw [Fintype.card_fin] at v
  exact v

theorem exact17 (n : ℕ) : Can 17 n ↔ n≤25 := by
  constructor
  · rintro ⟨q,next,emit,p⟩
    by_contra! h
    have v := lower p (k:=2) (by decide) (by change 26≤n;omega)
    rw [Fintype.card_fin] at v
    exact (show ¬(limit 2+1≤17) by decide) v
  intro h
  apply repeatTail 17 6 n (by decide) (by omega)
  intro i hi
  have v : ∀ i : Fin 8, bit (17+i.val)=bit (6+i.val) := by decide +kernel
  exact v ⟨i,by omega⟩

end TM17.Queue.Writer
#print axioms TM17.Queue.Writer.lower
#print axioms TM17.Queue.Writer.full
#print axioms TM17.Queue.Writer.exactStates
#print axioms TM17.Queue.Writer.exact17
