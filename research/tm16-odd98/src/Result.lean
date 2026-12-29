import Rows
/-! The observer's regular language on the uninterrupted execution.
A signal is dated at the initial M, even though it can only be recognized
at the final M. The actual 16-state table is total. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM16.Bridge
open ZeroStart S

def trace (t : ℕ) := iter step blank t
def Event (t : ℕ) := ∃ x, trace t=some x ∧ signal x
def First (t : ℕ) := Event t ∧ ∀ j, j<t → ¬Event j

theorem always (t : ℕ) : ∃ x, trace t=some x := by
  induction t with
  | zero => exact ⟨_,rfl⟩
  | succ t ih =>
    obtain ⟨x,h⟩ := ih
    change ∃ y, (trace t).bind step=some y
    rw [h,Option.bind_some]
    exact Option.ne_none_iff_exists'.mp (live x)

theorem never (t : ℕ) : ¬Stops step blank t := by
  rintro ⟨x,_,stop⟩
  exact live x stop

theorem agrees (t : ℕ) (x : Frame) :
    iter observe blank t=some x ↔ trace t=some x ∧ ∀ j, j<t → ¬Event j := by
  induction t generalizing x with
  | zero => simp [iter,trace]
  | succ t ih =>
    change (iter observe blank t).bind observe = some x ↔
      (trace t).bind step=some x ∧ ∀ j, j<t+1 → ¬Event j
    constructor
    · intro h
      obtain ⟨y,hy,k⟩ := Option.bind_eq_some_iff.mp h
      obtain ⟨e,r⟩ := (ih y).mp hy
      have no : ¬signal y := by
        intro a
        rw [(observed _).mpr a] at k
        contradiction
      rw [e,Option.bind_some]
      refine ⟨by simpa [observe,no] using k,?_⟩
      intro j b
      by_cases jl : j<t
      · exact r j jl
      rw [show j=t by omega]
      rintro ⟨w,f,u⟩
      rw [e] at f
      exact no ((Option.some.inj f).symm ▸ u)
    · rintro ⟨h,r⟩
      obtain ⟨y,hy,k⟩ := Option.bind_eq_some_iff.mp h
      have no : ¬signal y := fun a => r t (by omega) ⟨y,hy,a⟩
      rw [(ih y).mpr ⟨hy,fun j b => r j (by omega)⟩,Option.bind_some]
      simpa [observe,no] using k

theorem firstIff (t : ℕ) : First t ↔ Stops observe blank t := by
  constructor
  · rintro ⟨⟨x,u,b⟩,a⟩
    exact ⟨x,(agrees _ _).mpr ⟨u,a⟩,(observed _).mpr b⟩
  · rintro ⟨x,u,b⟩
    obtain ⟨p,h⟩ := (agrees _ _).mp u
    exact ⟨⟨x,p,(observed _).mp b⟩,h⟩

theorem earlier {t : ℕ} (s : Event t) : ∃ k, k≤t ∧ First k := by
  classical
  have ex : ∃ k, Event k := ⟨_,s⟩
  exact ⟨Nat.find ex,Nat.find_min' ex s,Nat.find_spec ex,fun _ h => Nat.find_min ex h⟩

theorem small {n : ℕ} (a : BadEven n) : 12 ≤ n := by
  obtain ⟨lo,⟨k,eq⟩,b⟩ := a
  by_contra! bad
  rcases (by omega : n=4 ∨ n=6 ∨ n=8 ∨ n=10) with rfl|rfl|rfl|rfl
  · exact b 2 2 (by decide) (by decide) rfl
  · exact b 3 3 (by decide) (by decide) rfl
  · exact b 3 5 (by decide) (by decide) rfl
  · exact b 3 7 (by decide) (by decide) rfl

theorem allRows :
    ((∃ t, Stops observe blank t) ↔ ∃ k, BadEven (4+2*k)) ∧
    (∀ t, Stops observe blank t → ∃ k, BadEven (4+2*k) ∧ k≤t) := by
  apply by_rows observe blank (fun k => row (4+2*k)) (fun k => BadEven (4+2*k))
    4 2286 (fun _ b => by have := small b; omega) (by decide) openRow
  intro k hk
  have even : Even (4+2*k) := ⟨k+2,by omega⟩
  rcases visit (4+2*k) (by omega) even with ⟨no,t,p⟩|⟨good,go⟩
  · exact Or.inl ⟨(rowIndex k).mpr no,t,_,p,(observed _).mpr (failureSignal _ (by omega) even)⟩
  · right
    refine ⟨fun b => (rowIndex k).mp b good,?_⟩
    rw [show 4+2*(k+1)=4+2*k+2 by omega]
    exact go.time_pos (distinct _ (by omega))

theorem signalGoal :
    ((∃ t, Event t) ↔ ∃ n, BadEven n) ∧
      (∀ t, Event t → ∃ n, BadEven n ∧ n ≤ 2*t+4) := by
  have ok (t : ℕ) (a : Event t) : ∃ n, BadEven n ∧ n ≤ 2*t+4 := by
    obtain ⟨j,h,f⟩ := earlier a
    obtain ⟨k,b,le⟩ := allRows.2 j ((firstIff j).mp f)
    exact ⟨_,b,by omega⟩
  refine ⟨⟨?_,?_⟩,ok⟩
  · rintro ⟨t,a⟩
    obtain ⟨n,b,_⟩ := ok t a
    exact ⟨n,b⟩
  · rintro ⟨n,b⟩
    have lo := small b
    obtain ⟨k,h⟩ := b.2.1
    have eq : 4+2*(k-2)=n := by omega
    obtain ⟨t,v⟩ := allRows.1.mpr ⟨k-2,eq.symm ▸ b⟩
    exact ⟨t,((firstIff t).mpr v).1⟩
end TM16.Bridge
#print axioms TM16.Bridge.never
#print axioms TM16.Bridge.signalGoal
