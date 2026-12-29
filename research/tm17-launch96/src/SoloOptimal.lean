import Mathlib.Tactic.IntervalCases
import SoloSecond
import SoloCertA
import SoloCertB
/-! Exact optimum over at most one edited instruction and any blank start. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Solo.Edit

theorem certified (s : State) : check s=true := by
  rcases s with ⟨i,h⟩
  interval_cases i
  · exact cert0
  · exact cert1
  · exact cert2
  · exact cert3
  · exact cert4
  · exact cert5
  · exact cert6
  · exact cert7
  · exact cert8
  · exact cert9
  · exact cert10
  · exact cert11
  · exact cert12
  · exact cert13
  · exact cert14
  · exact cert15
  · exact cert16

def nearby (m : Machine 17) : Prop := ∃ k v, m=edit k v

theorem atMostOne (m : Machine 17) :
    nearby m ↔ ∃ k : Key, ∀ s b, (s,b)≠k → act m s b=act table s b := by
  constructor
  · rintro ⟨⟨j,c⟩,v,rfl⟩
    refine ⟨(j,c),?_⟩
    intro s b h
    by_cases e : s=j
    · subst s
      cases b <;> cases c <;> simp_all [act,edit]
    simp [act,edit,e]
  rintro ⟨⟨j,c⟩,h⟩
  refine ⟨(j,c),act m j c,?_⟩
  funext s
  by_cases e : s=j
  · subst s
    cases c
    · have f : (m j).2=(table j).2 := h j true (by simp)
      simp [act,edit,←f]
    have f : (m j).1=(table j).1 := h j false (by simp)
    simp [act,edit,←f]
  have f : (m s).1=(table s).1 := h s false (by simp [e])
  have g : (m s).2=(table s).2 := h s true (by simp [e])
  exact Prod.ext (by simpa [edit,e] using f) (by simpa [edit,e] using g)

variable {m : Machine 17} {s : State} {t : ℕ}
theorem allHits (near : nearby m) (ht : t≤68) :
    run m (blank s) t=some (row 6) ↔
      (m=fast ∧ shortStarts s (68-t)) ∨ (m=second ∧ s=16 ∧ t=68) := by
  constructor
  · obtain ⟨k,v,rfl⟩ := near
    intro hit
    rw [←view_vacant] at hit
    obtain ⟨rfl,h⟩ := soundScan (k:=k) (v:=v) (certified s) (by simp) ht hit
    rcases h with ⟨rfl,a⟩|⟨rfl,a,b⟩
    · exact .inl ⟨rfl,a⟩
    exact .inr ⟨rfl,a,by omega⟩
  rintro (⟨rfl,g⟩|⟨rfl,rfl,rfl⟩)
  · exact skip g ht
  exact sixtyEight

theorem optimum (near : nearby m) (ht : t≤32) :
    run m (blank s) t=some (row 6) ↔ t=32 ∧ s=16 ∧ m=fast := by
  constructor
  · intro hit
    rcases (allHits near (by omega : t≤68)).mp hit with ⟨rfl,g⟩|⟨_,_,e⟩
    · rcases g with ⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩|⟨rfl,h⟩
      · exact ⟨by omega,rfl,rfl⟩
      all_goals omega
    omega
  rintro ⟨rfl,rfl,rfl⟩
  exact thirtyTwo

theorem twoRows (near : nearby m) (ht : t≤68) {u n : ℕ} (lt : t≤u) (hn : 8≤n) :
    (run m (blank s) t=some (row 6) ∧ run m (blank s) u=some (row n)) ↔
      m=second ∧ s=16 ∧ t=68 ∧ u=188 ∧ n=8 := by
  constructor
  · rintro ⟨hit,later⟩
    rcases (allHits near ht).mp hit with ⟨rfl,_⟩|⟨rfl,rfl,rfl⟩
    · have h : run fast (blank 16) (32+(u-t))=some (row n) := by
        rw [run_add,thirtyTwo,←hit,←run_add,show t+(u-t)=u by omega,later]
      exact (neverWide n _ hn h).elim
    exact ⟨rfl,rfl,rfl,(precise hn).mp later⟩
  rintro ⟨rfl,rfl,rfl,rfl,rfl⟩
  exact ⟨sixtyEight,nextRow⟩

theorem costOfContinuing (near : nearby m)
    (hit : run m (blank s) t=some (row 6))
    {n u : ℕ} (lt : t≤u) (hn : 10≤n) (later : run m (blank s) u=some (row n)) :
    69≤t := by
  by_contra! small
  have := (twoRows near (by omega : t≤68) lt (by omega : 8≤n)).mp ⟨hit,later⟩
  omega

end TM17.Solo.Edit
#print axioms TM17.Solo.Edit.atMostOne
#print axioms TM17.Solo.Edit.allHits
#print axioms TM17.Solo.Edit.optimum
#print axioms TM17.Solo.Edit.twoRows
#print axioms TM17.Solo.Edit.costOfContinuing
