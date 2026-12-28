import BeaconEscape
/-! If any cell outside a fixed absolute interval is visited, the run
is live, or its head is in F or O one step past the right boundary and
will return without changing that blank. Relative coordinates allow
us to represent the interval by its right endpoint r. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Beacon.Boundary

def Box (N : ℕ) (r : ℤ) (x : Belt) :=
  ∀ i, i<r-(N:ℤ) ∨ r<i → x i=false

def Inside (N : ℕ) (c : Config 17) :=
  ∃ r : ℤ, 0≤r ∧ r≤(N:ℤ) ∧ Box N r c.2

def Bounded (N : ℕ) (c : Config 17) :=
  Inside N c ∨ ((c.1=5 ∨ c.1=14) ∧ Box N (-1) c.2)

variable {N : ℕ} {r : ℤ} {x : Belt} {s : State} {c y : Config 17}

theorem afterLeft (h : Box N r x) (low : 0≤r) (hi : r≤(N:ℤ)) (w : Bool) :
    Box N (r+1) (left x w) := by
  intro i out
  rw [left,ite_eq_right (show i + -1 ≠ 0 by omega)]
  exact h _ (by omega)

theorem afterRight (h : Box N r x) (low : 0≤r) (hi : r≤(N:ℤ)) (w : Bool) :
    Box N (r-1) (right x w) := by
  intro i out
  rw [right,ite_eq_right (show i+1≠0 by omega)]
  exact h _ (by omega)

theorem bounce (h : Box N (-1) x) :
    step machine (5,x)=some (12,left x false) ∧ Inside N (12,left x false) := by
  refine ⟨toLeft (h 0 (by omega)) rfl,0,by decide,by omega,?_⟩
  change Box N 0 (left x false)
  intro i out
  unfold left
  split
  · rfl
  · exact h _ (by omega)

theorem bounceO (h : Box N (-1) x) :
    step machine (14,x)=some (15,left x false) ∧ Inside N (15,left x false) := by
  refine ⟨toLeft (h 0 (by omega)) rfl,0,by decide,by omega,?_⟩
  change Box N 0 (left x false)
  intro i out
  unfold left
  split
  · rfl
  · exact h _ (by omega)

theorem innerStep (h : Inside N (s,x)) (g : step machine (s,x)=some y) :
    Bounded N y ∨ Live y := by
  obtain ⟨r,low,hi,box⟩ := h
  change Box N r x at box
  rw [stepView] at g
  change (act machine s (x 0)).map _=some y at g
  cases a : act machine s (x 0) with
  | none => rw [a] at g;contradiction
  | some m =>
    obtain ⟨w,d,q⟩ := m
    rw [a] at g
    obtain rfl := (Option.some.inj g).symm
    cases d with
    | false =>
      change Bounded N (q,left x w) ∨ Live (q,left x w)
      have u := afterLeft box low hi w
      by_cases edge : r=(N:ℤ)
      · right
        apply westLive (leftClass a)
        intro i le
        exact u i (by omega)
      exact Or.inl (Or.inl ⟨r+1,by omega,by omega,u⟩)
    | true =>
      change Bounded N (q,right x w) ∨ Live (q,right x w)
      have u := afterRight box low hi w
      by_cases edge : r=0
      · subst r
        rcases rightClass a with rightRay|f
        · right
          apply eastLive rightRay
          intro i le
          exact u i (by omega)
        exact Or.inl (Or.inr ⟨f,u⟩)
      exact Or.inl (Or.inl ⟨r-1,by omega,by omega,u⟩)

theorem boundedStep (h : Bounded N c) (g : step machine c=some y) :
    Bounded N y ∨ Live y := by
  obtain ⟨s,x⟩ := c
  rcases h with inside|⟨e,box⟩
  · exact innerStep inside g
  change s=5 ∨ s=14 at e
  rcases e with rfl|rfl
  · have both := bounce box
    rw [both.1] at g
    obtain rfl := (Option.some.inj g).symm
    exact Or.inl (Or.inl both.2)
  have both := bounceO box
  rw [both.1] at g
  obtain rfl := (Option.some.inj g).symm
  exact Or.inl (Or.inl both.2)

theorem laterLive (h : Live c) (g : step machine c=some y) : Live y := by
  intro t dead
  apply h (1+t)
  rw [run_add]
  change (step machine c).bind _=none
  rw [g,Option.bind_some,dead]

theorem confined {t : ℕ} (h : Inside N c) (g : run machine c t=some y) :
    Bounded N y ∨ Live y := by
  induction t generalizing y with
  | zero =>
    change some c=some y at g
    obtain rfl := Option.some.inj g
    exact Or.inl (Or.inl h)
  | succ t ih =>
    change (run machine c t).bind (step machine)=some y at g
    obtain ⟨u,path,last⟩ := Option.bind_eq_some_iff.mp g
    rcases ih path with ok|live
    · exact boundedStep ok last
    exact Or.inr (laterLive live last)

theorem smallBox (h : Bounded N c) :
    ∃ r : ℤ, -1≤r ∧ r≤(N:ℤ) ∧ Box N r c.2 := by
  rcases h with ⟨r,low,hi,m⟩|⟨_,m⟩
  · exact ⟨r,by omega,hi,m⟩
  · exact ⟨-1,by decide,by omega,m⟩

theorem viewInside (a : Tape 17) : Inside (a.left.length+a.right.length) (view a) := by
  refine ⟨a.right.length,by omega,by omega,?_⟩
  intro i all
  cases i with
  | ofNat i =>
    rw [show Int.ofNat i=(i:ℤ) from rfl] at all
    cases i with
    | zero => omega
    | succ i =>
      change a.right[i]?.getD false=false
      rw [List.getElem?_eq_none (by omega)]
      rfl
  | negSucc i =>
    change a.left[i]?.getD false=false
    rw [List.getElem?_eq_none (by omega)]
    rfl

end TM17.Beacon.Boundary
#print axioms TM17.Beacon.Boundary.bounce
#print axioms TM17.Beacon.Boundary.confined
#print axioms TM17.Beacon.Boundary.viewInside
