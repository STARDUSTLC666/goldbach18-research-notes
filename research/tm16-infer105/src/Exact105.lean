import Total
import Compare17
import Rigid105
import Fates
/-! Exact state bounds. The five pieces need not form part of a
single run, nor do they specify the name of a single state. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 90000
namespace Infer105
open ZeroStart
variable {m : Table}

def Matches (m : Table) := ∃ u, Consistent sample m u

theorem recognized (a : Matches m) : Classified m := by
  obtain ⟨_,h⟩ := a
  exact identify h

theorem allNine {v : ℕ} (hv : v ∈ digits) : Matches (table v) :=
  records (List.all_eq_true.mp examples v hv)

theorem transport {v : ℕ} {e : Q} (h : Fits m v e) : Matches m := by
  obtain ⟨q,g⟩ := allNine (nine.mp h.1)
  have s := connects h.2.2
  refine ⟨fun i => e (q i).val,?_⟩
  intro i a
  rw [s _ _,g i a]
  unfold answer
  split <;> rfl

theorem precisely {m : Table} :
    Matches m ↔ ∃! v, ∃ e, Fits m v e := by
  constructor
  · intro g
    obtain ⟨v,e,h⟩ := recognized g
    refine ⟨v,⟨e,h⟩,?_⟩
    rintro w ⟨f,r⟩
    exact (rigid r (show Fits m v e from h)).1
  · rintro ⟨v,⟨e,h⟩,_⟩
    exact transport h

theorem attains : Matches (table 210) ∧ Stops (step (table 210)) (3,zero) 3 :=
  ⟨allNine (by decide),sharp⟩

theorem useOnes (g : Matches m) (s : Fin 16) : m s true≠none := by
  have yes : (digits.all fun v => decide (∀ q, table v q true ≠ none))=true := by decide +kernel
  obtain ⟨v,e,hv,num,r⟩ := classLink (recognized g)
  obtain ⟨i,b,rfl⟩ := num.2 s
  have ok := of_decide_eq_true (List.all_eq_true.mp yes v hv) ⟨i,b⟩
  have a := r ⟨i,b⟩ true
  change m (e i) true=_ at a
  rw [a]
  cases z : table v ⟨i,b⟩ true with
  | none => contradiction
  | some q => simp

open General (Builds liftTable)
theorem minObservation : IsLeast {r | ∃ p : Machine r, General.Matches p} 16 := by
  refine ⟨⟨table 210,attains.1⟩,?_⟩
  rintro r ⟨p,h⟩
  by_contra! low
  have a : Matches (liftTable (by omega : r≤16) p) := General.keep _ h
  have b := useOnes a ⟨r,low⟩
  apply b
  simp [liftTable]

theorem excludesBuilds (h : Matches m) : ¬ Builds m := by
  rintro ⟨s,k,y,p,l⟩
  exact l (neverSeeds (recognized h) (s:=s) (k:=k) p)

theorem minBoot :
    IsLeast {r | ∃ p : Machine r, General.Matches p ∧ Builds p} 17 := by
  refine ⟨⟨General.approved,General.upper.1,General.upper.2.1⟩,?_⟩
  rintro r ⟨p,h,s,k,y,bad,l⟩
  by_contra! low
  have t : r≤16 := by omega
  have a : Matches (liftTable t p) := General.keep t h
  apply excludesBuilds a
  exact ⟨General.liftState t s,k,General.liftFrame t y,
    General.preserve t p (s,zero) y k bad,l⟩

theorem noTwoMarks (h : Matches m) (s : Fin 16) (k : ℕ) (y : Frame)
    (p : iter (step m) (s,zero) k=some y) (a b : ℕ)
    (u : y.2 (.ofNat a)=true) (w : y.2 (.ofNat b)=true) : a=b := by
  exact Int.ofNat_inj.mp (neverSeeds (recognized h) p b w _ u)

theorem noSplit (h : Matches m) (s : Fin 16) (k : ℕ) (y : Frame)
    (p : iter (step m) (s,zero) k=some y) (a b : ℕ)
    (u : y.2 (.negSucc a)=true) (w : y.2 (.ofNat b)=true) : False := by
  have := neverSeeds (recognized h) p b w _ u
  contradiction

def Site (m : Table) (s : Fin 16) :=
  let halt := Stops (step m) (s,zero)
  ((∃ t, halt t) ↔ (∃ n, BadEven n)) ∧
  (∀ t, halt t → ∃ n, BadEven n ∧ n≤2*t+4)

theorem tiny {n : ℕ} (b : BadEven n) : 10<n := by
  obtain ⟨lo,⟨i,g⟩,neg⟩ := b
  by_contra! l
  have u : n=4 ∨ n=6 ∨ n=8 ∨ n=10 := by omega
  rcases u with rfl|rfl|rfl|rfl
  · exact neg 2 2 (by decide) (by decide) rfl
  · exact neg 3 3 (by decide) (by decide) rfl
  · exact neg 3 5 (by decide) (by decide) rfl
  · exact neg 5 5 (by decide) (by decide) rfl

theorem criterion (h : Matches m) (s : Fin 16) :
    Site m s ↔ (∀ t, ¬Stops (step m) (s,zero) t) ∧ ∀ n, ¬BadEven n := by
  constructor
  · rintro ⟨iffH,bound⟩
    have a (t : ℕ) (hit : Stops (step m) (s,zero) t) : False := by
      obtain ⟨n,b,l⟩ := bound _ hit
      have := blankCap (recognized h) s hit
      have := tiny b
      omega
    refine ⟨a,fun n b => ?_⟩
    obtain ⟨t,g⟩ := iffH.mpr ⟨n,b⟩
    exact a _ g
  · rintro ⟨a,b⟩
    exact ⟨⟨fun ⟨t,g⟩ => (a t g).elim,fun ⟨n,g⟩ => (b n g).elim⟩,fun t g => (a t g).elim⟩
end Infer105
#print axioms Infer105.precisely
#print axioms Infer105.minObservation
#print axioms Infer105.minBoot
#print axioms Infer105.noTwoMarks
#print axioms Infer105.noSplit
#print axioms Infer105.criterion
