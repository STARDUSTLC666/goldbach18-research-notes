import HeadBand
/-! Record positions in absolute coordinates. A failed layer leaves a
global maximum of 3k+7. A successful one enters 3k+8 and 3k+9 on
consecutive steps at explicitly characterized times. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace New18.Head
open Tick (Prior schedule width bad_before)
variable {k t i : ℕ}

def Record (t : ℕ) (x : ℤ) := pos t=x ∧ ∀ i<t, pos i<x
def Visited (x : ℤ) := ∃ i, pos i=x
def Maximum (x : ℤ) := Visited x ∧ ∀ i, pos i≤x

lemma Record.unique {t s : ℕ} {x : ℤ} (a : Record t x) (b : Record s x) : t=s := by
  rcases lt_trichotomy t s with h|h|h
  · exact False.elim ((b.2 t h).ne a.1)
  · exact h
  exact False.elim ((a.2 s h).ne b.1)

lemma previous (h : Prior (k+1)) : Prior k := fun n e => h n (by omega)

lemma next (h : Prior k) (e : Represents (2*k+4)) : Prior (k+1) := by
  intro n l a b
  by_cases c : n=2*k+4
  · rwa [c]
  exact h _ (by omega) a b

theorem records (h : Prior (k+1)) :
    ∃ t, schedule (k+1)=t+(2*k+16) ∧ pos t=3*(k:ℤ)+7 ∧
      Record (t+1) (3*(k:ℤ)+8) ∧ Record (t+2) (3*(k:ℤ)+9) := by
  have a := previous h
  have z := successful (k:=k) (h _ (by omega) (by omega) (by omega))
  obtain ⟨s,w,f,v,x,y,_⟩ := z.peak
  have u (i : ℕ) (l : i≤schedule k+s) : pos i≤3*(k:ℤ)+7 := by
    by_cases b : i≤schedule k
    · have := past a b;omega
    rw [relative a (by omega)]
    have := f (i-schedule k) (by omega)
    omega
  have b : pos (schedule k+s+1)=3*(k:ℤ)+8 := by
    rw [Nat.add_assoc,offset a,x];omega
  refine ⟨schedule k+s,by rw [schedule];omega,by rw [offset a,v];omega,
    ⟨b,fun i l => by have := u i (by omega);omega⟩,
    by rw [Nat.add_assoc,offset a,y];omega,?_⟩
  intro i l
  by_cases c : i=schedule k+s+1
  · rw [c,b];omega
  have := u i (by omega)
  omega

theorem maximum_of_failure (f : FirstBad (2*k+4)) : Maximum (3*(k:ℤ)+7) := by
  have h : Prior k := f.2.2.2
  obtain ⟨v,s,w,z⟩ := failed f.2.2.1
  refine ⟨⟨schedule k+s,by rw [offset h,z];omega⟩,?_⟩
  intro i
  by_cases l : i≤schedule k
  · have := past h l;omega
  by_cases u : schedule (k+1)≤i
  · have := unit_range f u;omega
  rw [schedule] at u
  rw [relative h (by omega)]
  have := v.fits (m:=i-schedule k) (by omega)
  omega

theorem edge_iff (k : ℕ) : Visited (3*(k:ℤ)+7) ↔ Prior k := by
  constructor
  · rintro ⟨i,v⟩
    by_contra e
    obtain ⟨r,l,f⟩ := bad_before e
    have := (maximum_of_failure f).2 i
    omega
  intro h
  by_cases a : Represents (2*k+4)
  · obtain ⟨t,_,x,_⟩ := records (next h a)
    exact ⟨t,x⟩
  exact (maximum_of_failure (k:=k) ⟨by omega,by omega,a,h⟩).1

theorem gate_iff (k : ℕ) :
    Visited (3*(k:ℤ)+8) ↔ Prior (k+1) := by
  constructor
  · rintro ⟨i,v⟩
    by_contra e
    obtain ⟨r,l,f⟩ := bad_before e
    have := (maximum_of_failure f).2 i;omega
  intro h
  obtain ⟨t,_,_,a,_⟩ := records h
  exact ⟨_,a.1⟩

theorem right_iff (k : ℕ) :
    Visited (3*(k:ℤ)+9) ↔ Prior (k+1) := by
  constructor
  · rintro ⟨i,v⟩
    by_contra e
    obtain ⟨r,l,f⟩ := bad_before e
    have := (maximum_of_failure f).2 i;omega
  intro h
  obtain ⟨t,_,_,_,a⟩ := records h
  exact ⟨_,a.1⟩

theorem fails_iff (k : ℕ) : Maximum (3*(k:ℤ)+7) ↔ FirstBad (2*k+4) := by
  refine ⟨fun m => ?_,maximum_of_failure⟩
  have h := (edge_iff k).mp m.1
  refine ⟨by omega,by omega,fun e => ?_,h⟩
  obtain ⟨i,v⟩ := (gate_iff _).mpr (next h e)
  have := m.2 i;omega

theorem first_gate (k t : ℕ) :
    Record t (3*(k:ℤ)+8) ↔ Prior (k+1) ∧ t+(2*k+15)=schedule (k+1) := by
  constructor
  · intro a
    have h := (gate_iff k).mp ⟨_,a.1⟩
    obtain ⟨s,w,_,b,_⟩ := records h
    exact ⟨h,by rw [a.unique b];omega⟩
  rintro ⟨h,e⟩
  obtain ⟨s,w,_,b,_⟩ := records h
  rwa [show t=s+1 by omega]

theorem first_right (k t : ℕ) :
    Record t (3*(k:ℤ)+9) ↔ Prior (k+1) ∧ t+(2*k+14)=schedule (k+1) := by
  constructor
  · intro a
    have h := (right_iff k).mp ⟨_,a.1⟩
    obtain ⟨s,w,_,_,b⟩ := records h
    exact ⟨h,by rw [a.unique b];omega⟩
  rintro ⟨h,e⟩
  obtain ⟨s,w,_,_,b⟩ := records h
  rwa [show t=s+2 by omega]

theorem unbounded : FullNoRepeat ↔ ∀ z : ℤ, ∃ t, z<pos t := by
  rw [full_equivalence]
  constructor
  · intro g z
    have h : Prior (z.toNat+1) := fun n _ => g n
    exact ⟨_,by rw [origin h];omega⟩
  intro b
  by_contra ng
  obtain ⟨n,f⟩ := exists_first_bad ng
  have := f.1
  have := f.2.1
  obtain ⟨k,rfl⟩ : ∃ k,n=2*k+4 := ⟨(n-4)/2,by omega⟩
  obtain ⟨i,w⟩ := b (3*(k:ℤ)+7)
  exact w.not_ge ((maximum_of_failure f).2 i)

theorem extend_edge :
    GB ↔ ∀ k : ℕ, Visited (3*(k:ℤ)+7) → Visited (3*(k:ℤ)+8) := by
  simp only [edge_iff,gate_iff]
  refine ⟨fun g _ _ n _ => g n,fun step n e l => ?_⟩
  have a (k : ℕ) : Prior k := by
    induction k with
    | zero => intro m u _ h;omega
    | succ k ih => exact step k ih
  exact a n n (by omega) e l
end New18.Head
#print axioms New18.Head.records
#print axioms New18.Head.fails_iff
#print axioms New18.Head.first_gate
#print axioms New18.Head.first_right
#print axioms New18.Head.unbounded
#print axioms New18.Head.extend_edge
