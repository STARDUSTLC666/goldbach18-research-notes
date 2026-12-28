import Meet64
/-! Under the pair rules, eventual confluence is completely decidable by
finite prime tests up to the larger *input* sum. No nontermination or
termination assumption is needed, even in the case of two even sums. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace Goldbach18.Rule64
open Cross49 Rise56 Seed54 Patch60

variable {k p q a b n m i j : ℕ} {M : Machine k} {o z : Fin k}
    {x y u : Config k}

/-- Some complete configuration occurs on both deterministic paths. -/
def Merge (M : Machine k) (x y : Config k) : Prop :=
  ∃ n m u, run M x n = some u ∧ run M y m = some u

theorem swap : Merge M x y ↔ Merge M y x := by
  constructor <;> rintro ⟨i,j,t,h,g⟩ <;> exact ⟨j,i,t,g,h⟩

/-- Removing any known finite prefix of either trace preserves eventual
confluence. A meeting inside a removed prefix can be continued to its end. -/
theorem shift (e : reaches M x u) : Merge M x y ↔ Merge M u y := by
  obtain ⟨t,_,h⟩ := e
  constructor
  · rintro ⟨i,j,c,r,s⟩
    rcases Nat.le_total t i with g|g
    · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
      rw [run_add,h] at r
      exact ⟨d,j,c,r,s⟩
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [run_add,r] at h
    exact ⟨0,j+d,u,rfl,by rw [run_add,s];exact h⟩
  rintro ⟨i,j,c,r,s⟩
  exact ⟨t+i,j,c,by rw [run_add,h];exact r,s⟩

theorem lag (v : Valid M o z) (ha : 1≤a) (hb : 2≤b)
    (r : run M u n=some x) (s : run M (pair o a b) m=some x)
    (r' : run M u i=some y) (s' : run M (pair o a b) j=some y) :
    n+j=i+m := by
  rcases Nat.le_total n i with g|g
  · obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
    rw [run_add,r] at r'
    have t : run M (pair o a b) (m+d)=some y := by rw [run_add,s];exact r'
    have := unique_time v ha hb t s'
    omega
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le g
  rw [run_add,r'] at r
  have t : run M (pair o a b) (j+d)=some x := by rw [run_add,s'];exact r
  have := unique_time v ha hb t s
  omega

lemma nextHead (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (g : ¬ Silent p q) :
    reaches M (pair o p q) (pair o (p+q) 2) := by
  apply (row v hp hq).resolve_left
  rintro ⟨_,_,h⟩
  exact g (silent.mpr (must_quiet v hp hq h))

theorem level (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (e : p+q=a+b) :
    Merge M (pair o p q) (pair o a b) ↔ (Silent p q ↔ Silent a b) := by
  constructor
  · rintro ⟨n,m,c,r,s⟩
    constructor
    · intro g
      by_contra d
      exact collide v hp hq (silent.mp g) ha hb (.inr (.inr (.inl ⟨e,d⟩))) r s
    intro g
    by_contra d
    exact collide v ha hb (silent.mp g) hp hq (.inr (.inr (.inl ⟨e.symm,d⟩))) s r
  intro eq
  by_cases g : Silent p q
  · obtain ⟨n,r⟩ := terminal v (silent.mp g) hp hq
    obtain ⟨m,s⟩ := terminal v (silent.mp (eq.mp g)) ha hb
    rw [e] at r
    exact ⟨n,m,_,r,s⟩
  obtain ⟨n,_,r⟩ := nextHead v hp hq g
  obtain ⟨m,_,s⟩ := nextHead v ha hb (fun t => g (eq.mpr t))
  rw [e] at r
  exact ⟨n,m,_,r,s⟩

/-- The smaller-sum trace must leave each strictly earlier row. At the
common sum, both remaining searches must either succeed or fail together. -/
def passes (a b : ℕ) : ℕ → ℕ → ℕ → Bool
  | 0,p,q => decide (Silent p q ↔ Silent a b)
  | d+1,p,q => decide (¬Silent p q) && passes a b d (p+q) 2

theorem ordered (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b)
    (d : ℕ) (e : p+q+2*d=a+b) :
    Merge M (pair o p q) (pair o a b) ↔ passes a b d p q=true := by
  induction d generalizing p q with
  | zero =>
    rw [passes,decide_eq_true_eq]
    exact level v hp hq ha hb (by omega)
  | succ d ih =>
    rw [passes,Bool.and_eq_true,decide_eq_true_eq]
    constructor
    · intro f
      have g : ¬Silent p q := by
        intro h
        obtain ⟨_,_,_,r,s⟩ := f
        exact collide v hp hq (silent.mp h) ha hb (.inl (by omega)) r s
      exact ⟨g,(ih (p:=p+q) (q:=2) (by omega) le_rfl (by omega)).mp
        ((shift (nextHead v hp hq g)).mp f)⟩
    rintro ⟨g,h⟩
    exact (shift (nextHead v hp hq g)).mpr
      ((ih (p:=p+q) (q:=2) (by omega) le_rfl (by omega)).mpr h)

def compatible (p q a b : ℕ) : Bool :=
  decide ((p+q)%2=(a+b)%2) &&
    if p+q ≤ a+b then passes a b ((a+b-(p+q))/2) p q
    else passes p q ((p+q-(a+b))/2) a b

theorem classify (v : Valid M o z) (hp : 1≤p) (hq : 2≤q) (ha : 1≤a) (hb : 2≤b) :
    Merge M (pair o p q) (pair o a b) ↔ compatible p q a b=true := by
  rw [compatible,Bool.and_eq_true,decide_eq_true_eq]
  by_cases e : (p+q)%2=(a+b)%2
  · rw [and_iff_right e]
    split
    · exact ordered v hp hq ha hb _ (by omega)
    rw [swap]
    exact ordered v ha hb hp hq _ (by omega)
  constructor
  · rintro ⟨n,m,c,r,s⟩
    exfalso
    by_cases g : (p+q)%2=1
    · exact Change62.conflict v hp hq ha hb ⟨.inr g,.inl e⟩ r s
    exact Change62.conflict v ha hb hp hq ⟨.inr (by omega),.inl (Ne.symm e)⟩ s r
  exact fun h => (e h.1).elim

end Goldbach18.Rule64
#print axioms Goldbach18.Rule64.swap
#print axioms Goldbach18.Rule64.shift
#print axioms Goldbach18.Rule64.lag
#print axioms Goldbach18.Rule64.nextHead
#print axioms Goldbach18.Rule64.level
#print axioms Goldbach18.Rule64.ordered
#print axioms Goldbach18.Rule64.classify
