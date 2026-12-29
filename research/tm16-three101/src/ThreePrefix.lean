import ThreeSpec
import Mathlib.Data.Fintype.Card
/-! Sharp finite bounds on autonomous, one-symbol-per-step writers.
These results concern the exact stream and forbid neither revisits
to tape cells nor alternative encodings. -/
set_option autoImplicit false
set_option maxHeartbeats 4800000
namespace TM17.Three.Writer

/-- An autonomous finite-state output stream. No input, no work tape. -/
def Prints {α : Type} (q : ℕ → α) (next : α → α) (emit : α → Bool) (n : ℕ) :=
  (∀ i, q (i+1)=next (q i)) ∧ ∀ i<n, emit (q i)=bit i

def limit (k : ℕ) := base k+1

theorem close (k i : ℕ) (hi : i<limit k) :
    ∃ a, a<2*k+3 ∧ bit (i+a)=true := by
  induction k with
  | zero =>
    change i<1 at hi
    have : i=0 := by omega
    subst i
    exact ⟨0,by omega,marked 0⟩
  | succ k ih =>
    by_cases small : i<limit k
    · obtain ⟨a,b,c⟩ := ih small
      exact ⟨a,by omega,c⟩
    have m (j : ℕ) (l : i≤base k+j) (u : base k+j<i+(2*(k+1)+3))
        (e : bit (base k+j)=true) :
        ∃ a, a<2*(k+1)+3 ∧ bit (i+a)=true := by
      refine ⟨base k+j-i,by omega,?_⟩
      rwa [show i+(base k+j-i)=base k+j by omega]
    unfold limit at small hi
    rw [baseStep] at hi
    by_cases h : i≤base k+(target k+1)
    · apply m (target k+1) h (by unfold target at *;omega)
      exact (marks _ _ (by omega)).mpr (.inr (.inl rfl))
    by_cases u : i≤base k+(target k+4)
    · apply m (target k+4) u (by omega)
      exact (marks _ _ (by omega)).mpr (.inr (.inr rfl))
    apply m (target k+5) (by omega) (by omega)
    have z := marked (k+1)
    rwa [baseStep,Nat.add_assoc] at z

theorem gap (k a : ℕ) (h : a≤2*k+3) : bit (limit k+a)=false := by
  unfold limit
  rw [Nat.add_assoc]
  apply Bool.eq_false_iff.mpr
  rw [ne_eq,marks _ _ (by unfold target;omega)]
  unfold target
  omega

theorem endGap (k : ℕ) : bit (limit k+(2*k+4))=true := by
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

theorem separated (p : Prints q next emit n) {i j : ℕ}
    (lt : i<j) (lo : i<limit k) (hi : j≤limit k+1)
    (len : max j (limit k)+(2*k+3)≤n) : q i≠q j := by
  intro e
  let d := limit k-j
  have a : i+d<limit k := by unfold d;omega
  obtain ⟨b,u,w⟩ := close k _ a
  have f := copy p e (d+b) (by unfold d;omega) (by unfold d;omega)
  rw [←Nat.add_assoc,w,show j+(d+b)=limit k+(j+d+b-limit k) by unfold d;omega,
    gap _ _ (by unfold d;omega)] at f
  contradiction

theorem lower [Fintype α] (p : Prints q next emit n)
    (len : limit k+2*k+3≤n) : limit k+1≤Fintype.card α := by
  have inj : Function.Injective (fun i : Fin (limit k+1) => q i.val) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (separated p (k:=k) h (by omega) (by omega) (by omega) e).elim
    · exact Fin.ext h
    exact (separated p (k:=k) h (by omega) (by omega) (by omega) e.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

theorem full [Fintype α] (p : Prints q next emit n)
    (len : limit k+2*k+5≤n) : limit k+2≤Fintype.card α := by
  have sep (i j : Fin (limit k+2)) (lt : i.val<j.val) : q i.val≠q j.val := by
    by_cases h : i.val<limit k
    · exact separated p lt h (by omega) (by omega)
    intro e
    have g := copy p e (2*k+3) (by omega) (by omega)
    rw [show i.val=limit k by omega,gap k _ le_rfl,
      show j.val+(2*k+3)=limit k+(2*k+4) by omega,endGap] at g
    contradiction
  have inj : Function.Injective (fun i : Fin (limit k+2) => q i.val) := by
    intro i j e
    rcases lt_trichotomy i.val j.val with h|h|h
    · exact (sep i j h e).elim
    · exact Fin.ext h
    exact (sep j i h e.symm).elim
  simpa only [Fintype.card_fin] using Fintype.card_le_of_injective _ inj

def Can (s n : ℕ) := ∃ q : ℕ → Fin s, ∃ next emit, Prints q next emit n

theorem repeatTail (s a n : ℕ) (ha : a<s)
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
  have late (i : ℕ) : path (s+i)=path (a+i) := by
    induction i with
    | zero =>
      change path s=path a
      apply Fin.ext
      have a1 : path s=path (s-1+1) := congrArg path (show s=s-1+1 by omega)
      rw [a1,go,early _ (by omega),ite_eq_right (by omega),early a ha]
    | succ i ih =>
      rw [←Nat.add_assoc,←Nat.add_assoc a]
      exact congrArg step ih
  refine ⟨path,step,fun j => bit j.val,fun _ => rfl,?_⟩
  intro i hi
  change bit (path i).val=bit i
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases h : i<s
    · rw [early i h]
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
    rw [late,ih _ (by omega) (by omega),word d hi]

def jump (k : ℕ) := base k+2*k+4
def minimum (n s : ℕ) := Can s n ∧ ∀ w, Can w n → s≤w

theorem atJump (k n : ℕ) (lo : jump k≤n) (hi : n≤jump k+1) :
    minimum n (base k+2) := by
  unfold jump at *
  constructor
  · apply repeatTail _ (base k+1) _ (by omega)
    intro i h
    rw [show base k+2+i=limit k+(1+i) by unfold limit;omega, gap k _ (by omega),
      show base k+1+i=limit k+i by rfl,gap k _ (by omega)]
  rintro s ⟨q,next,emit,p⟩
  have v := lower p (k:=k) (by unfold limit;omega)
  rw [Fintype.card_fin] at v
  exact v

theorem afterJump (k n : ℕ) (hk : 1≤k) (lo : jump k+2≤n) (hi : n<jump (k+1)) :
    minimum n (base k+3) := by
  constructor
  · obtain ⟨u,rfl⟩ : ∃ u,k=u+1 := ⟨k-1,by omega⟩
    apply repeatTail _ (base u+1)
    · rw [baseStep];omega
    intro i h
    by_cases lt : i<2*(u+1)+6
    · rw [show base (u+1)+3+i=base (u+1)+(3+i) by omega,
        show base u+1+i=base u+(1+i) by omega]
      apply Bool.eq_iff_iff.mpr
      rw [marks _ _ (by unfold target;omega),marks _ _ (by unfold target;omega)]
      unfold target
      omega
    let d := i-(2*(u+1)+6)
    have e : base (u+1)+3+i=base (u+1+1)+d := by
      rw [baseStep (u+1)]
      unfold d target
      omega
    have f : base u+1+i=base (u+1)+d := by
      rw [baseStep]
      unfold d target
      omega
    unfold jump at hi
    rw [e,f]
    apply Bool.eq_iff_iff.mpr
    rw [marks _ _ (by unfold target;omega),marks _ _ (by unfold target;omega)]
    unfold target
    omega
  rintro s ⟨q,next,emit,p⟩
  have v := full p (k:=k) (by unfold limit;unfold jump at lo;omega)
  rw [Fintype.card_fin] at v
  exact v

theorem exactStates (k : ℕ) (hk : 1≤k) :
    Can (base k+3) (base (k+1)) ∧ ∀ s, Can s (base (k+1)) → base k+3≤s :=
  afterJump k _ hk (by unfold jump;rw [baseStep];unfold target;omega) (by unfold jump;omega)

theorem exact16 (n : ℕ) : Can 16 n ↔ n≤27 := by
  constructor
  · rintro ⟨q,next,emit,p⟩
    by_contra! h
    have v := lower p (k:=2) (by change 28≤n;omega)
    rw [Fintype.card_fin] at v
    exact (show ¬(limit 2+1≤16) by decide) v
  intro h
  apply repeatTail 16 5 n (by decide)
  intro i hi
  have v : ∀ i : Fin 11, bit (16+i.val)=bit (5+i.val) := by decide +kernel
  exact v ⟨i,by omega⟩

end TM17.Three.Writer
#print axioms TM17.Three.Writer.lower
#print axioms TM17.Three.Writer.full
#print axioms TM17.Three.Writer.exactStates
#print axioms TM17.Three.Writer.exact16
#print axioms TM17.Three.Writer.atJump
#print axioms TM17.Three.Writer.afterJump
