import WideRun
/-! An observation at a large displacement rules out any earlier
repetition. This treats the full tape in head-relative coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Wide

def Distinct (M : Machine 17) (x : Config 17) :=
  ∀ i j : ℕ, i<j → run M x i ≠ run M x j

def bounded (x : Config 17) (r : ℕ) :=
  ∀ i : ℤ, i< -(r:ℤ) ∨ (r:ℤ)<i → x.2 i=false

variable {x y : Config 17} {t r i j p q : ℕ}

theorem finite (z : Tape 17) : bounded (view z) (z.left.length+z.right.length) := by
  intro a ha
  cases a with
  | negSucc n =>
    change z.left[n]?.getD false=false
    rw [List.getElem?_eq_none (by omega)]
    rfl
  | ofNat n =>
    rw [show Int.ofNat n=(n:ℤ) from rfl] at ha
    cases n with
    | zero => omega
    | succ n =>
      change z.right[n]?.getD false=false
      rw [List.getElem?_eq_none (by omega)]
      rfl

theorem boundstep (b : bounded x r) (h : step machine x=some y) : bounded y (r+1) := by
  change (act machine x.1 (x.2 0)).map _=some y at h
  cases f : act machine x.1 (x.2 0) with
  | none => rw [f] at h;contradiction
  | some a =>
    rw [f] at h
    rw [←Option.some.inj h]
    intro z hz
    change (if z+(if a.2.1 then (1:ℤ) else -1)=0 then a.1 else
      x.2 (z+(if a.2.1 then (1:ℤ) else -1)))=false
    split <;> split <;> first | omega | exact b _ (by omega)

theorem boundrun (b : bounded x r) (h : run machine x t=some y) :
    bounded y (r+t) := by
  induction t generalizing y with
  | zero => rwa [←Option.some.inj h]
  | succ t ih =>
    rw [run_add] at h
    cases f : run machine x t with
    | none => rw [f] at h;contradiction
    | some z =>
      rw [f] at h
      exact boundstep (ih f) h

theorem small (lt : i<j) (h : run machine x i=run machine x j) (u : ℕ) :
    ∃ k, k<j ∧ run machine x u=run machine x k := by
  induction u using Nat.strong_induction_on with
  | ind u ih =>
    by_cases le : u<j
    · exact ⟨u,le,rfl⟩
    obtain ⟨k,hk,g⟩ := ih (i+(u-j)) (by omega)
    refine ⟨k,hk,?_⟩
    rw [←g,show u=j+(u-j) by omega,run_add,←h]
    rw [show j+(u-j)-j=u-j by omega,run_add]

theorem far (b : bounded x r)
    (large : ∀ m : ℕ, ∃ t y, run machine x t=some y ∧
      ∃ a : ℤ, (a< -(m:ℤ) ∨ (m:ℤ)<a) ∧ y.2 a=true) :
    Distinct machine x := by
  intro i j lt h
  obtain ⟨u,z,g,a,hi,e⟩ := large (r+j)
  obtain ⟨k,hk,s⟩ := small lt h u
  rw [s] at g
  have bad := boundrun b g a (by omega)
  rw [bad] at e
  contradiction

theorem endMark (p : ℕ) (hq : 3≤q) (j : ℕ) :
    (view (done p q j)).2 (.negSucc (j+1))=true := by
  change (zero j (false::one q (false::one p [false])))[j+1]?.getD false=true
  rw [zero,read_rep]
  right
  refine ⟨by omega,?_⟩
  rw [show j+1-j=1 by omega]
  obtain ⟨k,rfl⟩ : ∃ k,q=k+1 := ⟨q-1,by omega⟩
  rfl

theorem pairMark (p : ℕ) (hq : 3≤q) : (pair p q).2 (↑q:ℤ)=true := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+3 := ⟨q-3,by omega⟩
  change (one (k+1) [false])[k]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)

theorem distinct (st : Stable p) (hq : 3≤q) : Distinct machine (pair p q) := by
  apply far (finite _)
  intro m
  by_cases odd : q%2=1
  · obtain ⟨k,t,_,_,_,g⟩ := oddRun st hq odd
    exact ⟨_,_,g m,.negSucc (m+1),by omega,endMark _ (by omega) m⟩
  obtain ⟨t,_,g⟩ := evenRun st (show 4≤q by omega) (by omega) m
  exact ⟨t,_,g,↑(q+2*m),by omega,pairMark _ (by omega)⟩

theorem earlier {u : ℕ} (go : run machine x u=some y) (ok : Distinct machine y) :
    Distinct machine x := by
  intro i j lt h
  have same : run machine x (i+u)=run machine x (j+u) := by rw [run_add,run_add,h]
  rw [Nat.add_comm i u,Nat.add_comm j u,run_add,run_add,go] at same
  exact ok i j lt same

end TM17.Wide
#print axioms TM17.Wide.far
#print axioms TM17.Wide.distinct
#print axioms TM17.Wide.earlier
