import CountProbe
/-! A descending list of all ordered decompositions and a probe-independent
base cost. The variable m denotes the number of candidates still to test. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Three.Count
variable {m n c p q : ℕ}

def good : ℕ → ℕ → List (ℕ × ℕ)
  | 0,_ => []
  | m+1,q =>
    if (m+2).Prime ∧ q.Prime then (m+2,q)::good m (q+1)
    else good m (q+1)

def baseTime : ℕ → ℕ → ℕ
  | 0,_ => 0
  | m+1,q => localTime (m+2) q + baseTime m (q+1)

def work (m q c : ℕ) := baseTime m q + extra c * (good m q).length

theorem goodMember (m q a b : ℕ) :
    (a,b) ∈ good m q ↔
      a.Prime ∧ b.Prime ∧ a+b=m+1+q ∧ a≤m+1 ∧ q≤b := by
  induction m generalizing q with
  | zero =>
    constructor
    · simp [good]
    rintro ⟨h,_,_,l,_⟩
    have := h.two_le
    omega
  | succ m ih =>
    rw [good]
    split
    · next ok =>
      rw [List.mem_cons,ih]
      constructor
      · rintro (h|⟨u,v,e,i,j⟩)
        · cases h
          exact ⟨ok.1,ok.2,rfl,le_rfl,le_rfl⟩
        exact ⟨u,v,by omega,by omega,by omega⟩
      rintro ⟨u,v,e,i,j⟩
      by_cases high : a=m+2
      · exact Or.inl (Prod.ext high (by change b=q;omega))
      exact Or.inr ⟨u,v,by omega,by omega,by omega⟩
    next no =>
      rw [ih]
      constructor
      · rintro ⟨u,v,e,i,j⟩
        exact ⟨u,v,by omega,by omega,by omega⟩
      rintro ⟨u,v,e,i,j⟩
      have ne : a≠m+2 := fun h => no ⟨h ▸ u,(show b=q by omega) ▸ v⟩
      exact ⟨u,v,by omega,by omega,by omega⟩

theorem ordered (m q : ℕ) :
    (good m q).Pairwise (fun x y => y.1<x.1) := by
  induction m generalizing q with
  | zero => exact .nil
  | succ m ih =>
    rw [good]
    split
    · refine .cons ?_ (ih _)
      rintro ⟨a,b⟩ h
      have lo := ((goodMember _ _ _ _).mp h).2.2.2.1
      change a<m+2
      omega
    exact ih _

def pairs (n : ℕ) := good (n-3) 2
def count (n : ℕ) := (pairs n).length
def overhead (n : ℕ) := n+10+baseTime (n-3) 2+1
def duration (n c : ℕ) := overhead n + extra c * count n

theorem membership (hn : 4≤n) :
    (p,q) ∈ pairs n ↔ p.Prime ∧ q.Prime ∧ p+q=n := by
  rw [pairs,goodMember]
  constructor
  · rintro ⟨a,b,e,_,_⟩
    exact ⟨a,b,by omega⟩
  rintro ⟨a,b,e⟩
  have := b.two_le
  exact ⟨a,b,by omega,by omega,by omega⟩

theorem distinct (n : ℕ) : (pairs n).Nodup := by
  apply (ordered (n-3) 2).imp
  intro a b h e
  subst b
  exact Nat.lt_irrefl _ h

theorem positiveCount (hn : 4≤n) : 0<count n ↔ Has n := by
  constructor
  · intro pos
    obtain ⟨⟨p,q⟩,h⟩ := List.exists_mem_of_length_pos pos
    exact ⟨p,q,(membership hn).mp h⟩
  rintro ⟨p,q,a,b,e⟩
  exact List.length_pos_of_mem ((membership hn).mpr ⟨a,b,e⟩)

theorem workStep (m q c : ℕ) :
    work (m+1) q c =
      (localTime (m+2) q + if (m+2).Prime ∧ q.Prime then extra c else 0) +
        work m (q+1) c := by
  unfold work
  rw [baseTime,good]
  split
  · rw [List.length_cons,Nat.mul_succ]
    omega
  omega

theorem allSteps (hc : 2≤c) (bad : ¬c.Prime) (m : ℕ) (hq : 2≤q) (l r : Bits) :
    Go table (work m q c) (point (m+1) q l (gap c r))
      (point 1 (m+1+q-1) l (gap c r)) := by
  induction m generalizing q with
  | zero =>
    rw [show 0+1+q-1=q by omega]
    exact Go.refl _ _
  | succ m ih =>
    rw [workStep,show m+1+1+q-1=m+1+(q+1)-1 by omega]
    exact (cycle hc bad (by omega : 2≤m+2) hq l r).plus
      (ih (q:=q+1) (by omega))

theorem finish (hn : 4≤n) (hc : 2≤c) (bad : ¬c.Prime) (l r : Bits) :
    Go table (duration n c) (start l (frame n (gap c r))) (terminal n l (gap c r)) := by
  have track := allSteps hc bad (n-3) (by decide : 2≤2) l r
  rw [show n-3+1+2-1=n-1 by omega,show n-3+1=n-2 by omega] at track
  have endPath := ((load hn l _).plus track).plus (stop (by omega : 1≤n) l (gap c r))
  exact endPath.time (by unfold duration overhead count pairs work;omega)

end TM17.Three.Count
#print axioms TM17.Three.Count.membership
#print axioms TM17.Three.Count.distinct
#print axioms TM17.Three.Count.positiveCount
#print axioms TM17.Three.Count.finish
