import FlowLogic62
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 16000
namespace New18.Room.Flow62
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58 Flow59 Flow60
variable {i j k t u a b n m s p q : ℕ} {c d : ℤ}


def shift (s : ℕ) (b : Bool) : ℕ :=
  if b then
    if s=1 ∨ 4≤s then 2 else if s=2 then 3 else 0
  else if 3≤s ∧ s≤30 then s+1 else 1

lemma small (s : ℕ) (b : Bool) : shift s b < 32 := by
  unfold shift
  split_ifs <;> omega

def machine : Monitor (Fin 32) where
  start := 0
  advance s b := ⟨shift s.val b,small _ _⟩
  output s b := decide (s.val=31) && b

variable (f : ℕ → Bool)
def state (n : ℕ) := (Flow62.reg machine f n).val

lemma update (n : ℕ) : state f (n+1)=shift (state f n) (f n) := rfl
lemma zero : state f 0=0 := rfl

lemma bound (n : ℕ) : state f n ≤ n := by
  induction n with
  | zero => exact le_of_eq (zero _)
  | succ n ih =>
    rw [update,shift]
    split_ifs <;> omega

lemma below (n : ℕ) : (state f (n+1)=1 ∨ 4≤state f (n+1)) ↔ f n=false := by
  rw [update,shift]
  cases f n <;> split_ifs <;> simp_all

lemma first (n : ℕ) : state f (n+2)=2 ↔ f n=false ∧ f (n+1)=true := by
  rw [update,shift,←below]
  cases f (n+1) <;> split_ifs <;> simp_all
  omega

lemma backStep (n : ℕ) (l : 2≤k) (r : k≤30) :
    state f (n+1)=k+1 ↔ state f n=k ∧ f n=decide (k≤2) := by
  rw [update,shift]
  cases f n <;> by_cases h : k≤2 <;> split_ifs <;> simp_all <;> omega

lemma prefixLength (t a : ℕ) (l : 1≤a) (r : a≤30) :
    state f (t+a+1)=a+1 ↔
      f t=false ∧ ∀ i, 1 ≤ i → i≤a → f (t+i)=decide (i≤2) := by
  induction a,l using Nat.le_induction with
  | base =>
    rw [first]
    exact and_congr_right fun _ => ⟨fun h i u v => by rw [show i=1 by omega];exact h,
      fun h => h _ (by decide : 1≤1) le_rfl⟩
  | succ a l ih =>
    rw [←Nat.add_assoc,backStep f _ (by omega) (by omega),ih (by omega)]
    constructor
    · rintro ⟨⟨z,g⟩,u⟩
      refine ⟨z,fun i x y => ?_⟩
      rcases y.eq_or_lt with rfl|v
      · rw [←Nat.add_assoc];exact u
      exact g i x (by omega)
    rintro ⟨z,g⟩
    exact ⟨⟨z,fun i x y => g i x (by omega)⟩,by rw [Nat.add_assoc];exact g _ (by omega) le_rfl⟩

theorem read32 (t : ℕ) : detect machine f (t+31)=true ↔ Subword f t := by
  change (decide (state f (t+30+1)=31) && f (t+31))=true ↔ _
  rw [Bool.and_eq_true,decide_eq_true_eq,prefixLength f _ 30 (by decide) le_rfl,Subword,and_assoc]

theorem accurate : Accurate machine := by
  intro g n
  constructor
  · intro u
    have a : state g n=31 := of_decide_eq_true (Bool.and_eq_true _ _ |>.mp u).1
    have b := bound g n
    have d : n=n-31+31 := by omega
    exact ⟨_,d,(read32 _ _).mp (by rwa [←d])⟩
  rintro ⟨t,rfl,h⟩
  exact (read32 _ _).mpr h

theorem halfRate :
    FullNoRepeat ↔ ∀ c n, detect machine (along c 0) n=false :=
  allClear _ accurate

end New18.Room.Flow62
#print axioms New18.Room.Flow62.read32
#print axioms New18.Room.Flow62.accurate
#print axioms New18.Room.Flow62.halfRate
