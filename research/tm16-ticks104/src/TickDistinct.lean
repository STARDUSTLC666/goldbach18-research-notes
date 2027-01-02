import TickShort
import TickInfinite
/-! Five marks suffice for distinct summands. An infinite sequence of
rows tests arbitrary lower bounds, including distinct-summand Goldbach. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Three.Count.Cells
variable {n k t : ℕ}

def Unequal (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n ∧ a≠b

theorem twoOrMore (hn : 4≤n) : 1<count n ↔ Unequal n := by
  unfold count
  constructor
  · intro h
    obtain ⟨p,q,a,b,tail,e⟩ : ∃ p q a b tail, pairs n=(p,q)::(a,b)::tail := by
      cases l : pairs n with
      | nil => simp [l] at h
      | cons x xs =>
        cases xs with
        | nil => simp [l] at h
        | cons y ys => exact ⟨_,_,_,_,_,rfl⟩
    obtain ⟨hp,hq,eq⟩ := (membership hn (p:=p) (q:=q)).mp (by rw [e];simp)
    obtain ⟨ha,hb,ea⟩ := (membership hn (p:=a) (q:=b)).mp (by rw [e];simp)
    by_cases u : p≠q
    · exact ⟨_,_,hp,hq,eq,u⟩
    by_cases v : a≠b
    · exact ⟨_,_,ha,hb,ea,v⟩
    have d := distinct n
    rw [e,List.nodup_cons] at d
    exact (d.1 (List.mem_cons.mpr (.inl (Prod.ext (by change p=a;omega)
      (by change q=b;omega))))).elim
  rintro ⟨p,q,hp,hq,e,u⟩
  have a := (membership hn).mpr ⟨hp,hq,e⟩
  have b := (membership hn).mpr ⟨hq,hp,by omega⟩
  cases l : pairs n with
  | nil => simp [l] at a
  | cons x xs =>
    cases xs with
    | nil =>
      rw [l,List.mem_singleton] at a b
      exact False.elim (u (congrArg Prod.fst (a.trans b.symm)))
    | cons y ys => simp

theorem fiveMarks (hn : 4≤n) :
    1+(frame n (short 1)).count true = 5 ∧
    ((∃ t, HaltAt normalized (compact n 1) t) ↔ ¬Unequal n) := by
  refine ⟨shortMarks n 1,?_⟩
  rw [shortThreshold hn,←twoOrMore hn];omega

def scan (a : ℕ) (f : ℕ→ℕ) : Series := fun j => (a+2*j,f (a+2*j))

theorem thresholdSeries (ha : 4≤n) (f : ℕ→ℕ) :
    (∃ t, HaltAt normalized (stream (scan n f)) t) ↔
    ∃ a, n≤a ∧ a%2=n%2 ∧ count a ≤ f a := by
  rw [allRows (w:=scan n f) (by intro j;change 4≤n+2*j;omega)]
  constructor
  · rintro ⟨i,h⟩
    exact ⟨n+2*i,by omega,by omega,h⟩
  rintro ⟨a,ha',par,h⟩
  refine ⟨(a-n)/2,?_⟩
  unfold fails scan
  rw [show n+2*((a-n)/2)=a by omega]
  exact h

def evenDistinct := stream (scan 8 (fun _ => 1))
theorem strengthened : (∃ t, HaltAt normalized evenDistinct t) ↔
    ∃ a, 8≤a ∧ a%2=0 ∧ ¬Unequal a := by
  unfold evenDistinct
  rw [thresholdSeries (by decide : 4≤8)]
  constructor
  · rintro ⟨a,h,e,g⟩
    exact ⟨a,h,e,by rw [←twoOrMore (by omega : 4≤a)];omega⟩
  rintro ⟨a,h,e,g⟩
  rw [←twoOrMore (by omega : 4≤a)] at g
  exact ⟨a,h,e,by omega⟩

theorem strengthenedBound (h : HaltAt normalized evenDistinct t) :
    ∃ a, 8≤a ∧ a%2=0 ∧ ¬Unequal a ∧ 8*a≤t+45 ∧
      ∀ b, 8≤b → b<a → b%2=0 → Unequal b := by
  obtain ⟨i,_,⟨bad,early⟩,le,_⟩ := rowAtStop (w:=scan 8 (fun _ => 1))
    (by intro j;change 4≤8+2*j;omega) h
  change 14*i+(8+2*i)+11≤t at le
  change count (8+2*i) ≤ 1 at bad
  refine ⟨8+2*i,by omega,by omega,?_,by omega,?_⟩
  · rw [←twoOrMore (by omega : 4≤8+2*i)];omega
  intro b hb lt e
  have g := early ((b-8)/2) (by omega)
  change ¬count (8+2*((b-8)/2)) ≤ 1 at g
  rw [show 8+2*((b-8)/2)=b by omega] at g
  exact (twoOrMore (by omega)).mp (by omega)

end TM17.Three.Count.Cells
#print axioms TM17.Three.Count.Cells.fiveMarks
#print axioms TM17.Three.Count.Cells.thresholdSeries
#print axioms TM17.Three.Count.Cells.strengthened
#print axioms TM17.Three.Count.Cells.strengthenedBound
