import NextCut
/-! Of the 17 instructions reading one, only I1 is ever invoked by
any blank orbit. The other sixteen may be rewritten arbitrarily in
the deletion obstruction. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Next.Blank
variable {M : Machine 17} {s : Fin 17} {t : ℕ} {x : Config 17}

def early (s : Fin 17) (i : Fin 4) : Tape 17 :=
  (iterate machine (vacant s) i.val).getD (vacant s)

theorem firstFour : ∀ s (i : Fin 4),
    Go machine i.val (vacant s) (early s i) ∧
    ((early s i).here=true ↔ s=2 ∧ i.val=2) ∧
    ((early s i).here=true → (early s i).s=8) := by
  unfold Go
  decide +kernel

theorem zeroFrom (s : Fin 17) (n : ℕ) : (tail s n).here=false := by
  have h (k : ℕ) : (two k).here=false := by unfold two;split <;> rfl
  fin_cases s <;> first | rfl | exact h n | exact h (n+1)

theorem readOne (h : run machine (blank s) t=some x) :
    (x.2 0=true ↔ s=2 ∧ t=2) ∧ (x.2 0=true → x.1=8) := by
  by_cases short : t<4
  · obtain ⟨g,f,u⟩ := firstFour s ⟨t,short⟩
    have p := iterate_sound g
    rw [view_vacant,h] at p
    obtain rfl := Option.some.inj p
    exact ⟨f,u⟩
  have := small s 0
  obtain ⟨n,rfl⟩ : ∃ n, t=delay s+n := ⟨t-delay s,by omega⟩
  rw [orbit] at h
  obtain rfl := Option.some.inj h
  have e : (view (tail s n)).2 0=false := zeroFrom s n
  rw [e]
  exact ⟨iff_of_false (by decide) (by omega),fun f => by contradiction⟩

theorem noPoint (p q : ℕ) (big : 2≤p) (l r : Bits) :
    run machine (blank s) t≠some (view (point p q l r)) := by
  obtain ⟨k,rfl⟩ : ∃ k, p=k+2 := ⟨p-2,by omega⟩
  intro path
  have g := (readOne path).2 rfl
  exact absurd (show (12 : Fin 17)=8 from g) (by decide)

/-- Arbitrary edits on the sixteen unreachable instructions.
On the other eighteen, deletion or retention is allowed. -/
def Edit (M : Machine 17) : Prop :=
  ∀ q b, b=false ∨ q=8 → act M q b=none ∨ act M q b=act machine q b

def mask (M : Machine 17) : Machine 17 :=
  fun q => ((M q).1, if q=8 then (M q).2 else (machine q).2)

theorem canonical (h : Edit M) : Trim (mask M) := by
  intro q b
  cases b
  · exact h q false (Or.inl rfl)
  by_cases eq : q=8
  · subst q
    exact h 8 true (Or.inr rfl)
  right
  simp [act,mask,eq]

theorem agree (path : run machine (blank s) t=some x) :
    step (mask M) x=step M x := by
  simp only [step,mask]
  by_cases b : x.2 0=true
  · rw [ite_eq_left b,ite_eq_left b,ite_eq_left ((readOne path).2 b)]
  rw [ite_eq_right b,ite_eq_right b]

theorem runs (h : Edit M) (s : Fin 17) (t : ℕ) :
    run (mask M) (blank s) t=run M (blank s) t := by
  induction t with
  | zero => rfl
  | succ t ih =>
    rw [run_add,run_add M,←ih]
    cases g : run (mask M) (blank s) t with
    | none => rfl
    | some z => exact agree (sameRun (canonical h) g)

theorem stops (h : Edit M) : Stops (mask M) s t ↔ Stops M s t := by
  unfold Stops
  apply exists_congr
  intro y
  rw [←runs h]
  exact and_congr_right (fun p => by rw [agree (sameRun (canonical h) p)])

theorem editBound (h : Edit M) (halt : Stops M s t) : t≤3 :=
  stopBound (canonical h) ((stops h).mpr halt)

theorem editSpec (h : Edit M) : Spec M s ↔
    (¬∃ u, Stops M s u) ∧ (¬∃ n, Bad n) := by
  have e := specIff (s:=s) (canonical h)
  simp only [Spec,Timed,stops h] at e
  exact e

end TM17.Next.Blank
#print axioms TM17.Next.Blank.readOne
#print axioms TM17.Next.Blank.noPoint
#print axioms TM17.Next.Blank.editBound
#print axioms TM17.Next.Blank.editSpec
