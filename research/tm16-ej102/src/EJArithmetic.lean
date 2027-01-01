import TmGoldbach17BlankSearch
/-! Arithmetic dynamics of the EJ machine. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM102.EJ

def pick (n : ℕ) := Nat.findGreatest Nat.Prime (n-2)
def rest (n : ℕ) := n-pick n
def rowNext (n : ℕ) := if (rest n).Prime then n+2 else rest n + 1
def Valid (n : ℕ) : Prop := 6 ≤ n ∧ n%2=0

theorem maximal {p n : ℕ} (hp : p.Prime) (le : p ≤ n-2) : p ≤ pick n :=
  Nat.le_findGreatest le hp

theorem choice {n : ℕ} (h : Valid n) :
    3 ≤ pick n ∧ (pick n).Prime ∧ pick n ≤ n-2 ∧
    3 ≤ rest n ∧ rest n%2=1 ∧ pick n+rest n=n := by
  rcases h with ⟨big,ev⟩
  have lower : 3 ≤ pick n := maximal (by decide) (by omega)
  have prime : (pick n).Prime :=
    Nat.findGreatest_spec (P:=Nat.Prime) (show 3 ≤ n-2 by omega) (by decide)
  have upper : pick n ≤ n-2 := Nat.findGreatest_le _
  have par := prime.eq_two_or_odd
  unfold rest
  exact ⟨lower,prime,upper,by omega,by omega,by omega⟩

theorem backBound {n : ℕ} (h : Valid n) : 2*rest n ≤ n := by
  have big := h.1
  have ev := h.2
  obtain ⟨p,pp,lo,hi⟩ := Nat.bertrand (n/2-1) (by omega)
  have := maximal pp (show p ≤ n-2 by omega)
  unfold rest
  omega

theorem nextValid {n : ℕ} (h : Valid n) : Valid (rowNext n) ∧ rowNext n ≠ n := by
  obtain ⟨_,_,_,lo,par,_⟩ := choice h
  have bound := backBound h
  rcases h with ⟨big,ev⟩
  unfold rowNext Valid
  split
  · omega
  · rename_i np
    have n3 : rest n ≠ 3 := by intro e;rw [e] at np;exact np (by decide)
    omega

theorem iterValid {n : ℕ} (h : Valid n) (i : ℕ) : Valid (rowNext^[i] n) := by
  induction i with
  | zero => exact h
  | succ i ih =>
    rw [Function.iterate_succ_apply']
    exact (nextValid ih).1

set_option maxRecDepth 16384 in
theorem smallPrimes : ∀ i : Fin 46, (rest (6+2*i.val)).Prime := by decide +kernel

theorem smallStep {n : ℕ} (h : Valid n) (lo : n < 98) : (rest n).Prime := by
  rcases h with ⟨_,_⟩
  have a := smallPrimes ⟨(n-6)/2,by omega⟩
  change (rest (6+2*((n-6)/2))).Prime at a
  rw [show 6+2*((n-6)/2) = n by omega] at a
  exact a

theorem special : pick 98 = 89 ∧ rest 98 = 9 ∧ ¬(rest 98).Prime ∧ rowNext 98 = 10 :=
  by decide +kernel

/-- In any interval [n,n+84] with n even, at least one even m has
composites at m+1, m+3, m+5. The witnesses are 4,90,114,200 mod 210. -/
theorem gap {n : ℕ} (h : Valid n) (large : 100 ≤ n) :
    ∃ m, n ≤ m ∧ m ≤ n+84 ∧ m%2=0 ∧
    ¬(m+1).Prime ∧ ¬(m+3).Prime ∧ ¬(m+5).Prime := by
  have ev := h.2
  have smaller (x d : ℕ) (l : 2 ≤ d) (u : d < x) (modulo : x%d=0) : ¬x.Prime :=
    fun hp => (Nat.prime_def_lt'.mp hp).2 d l u (Nat.dvd_of_mod_eq_zero modulo)
  by_cases c1 : n%210 ≤ 4
  · refine ⟨n/210*210+4,by omega,by omega,by omega,?_,?_,?_⟩
    · exact smaller _ 5 (by omega) (by omega) (by omega)
    · exact smaller _ 7 (by omega) (by omega) (by omega)
    · exact smaller _ 3 (by omega) (by omega) (by omega)
  by_cases c2 : n%210 ≤ 90
  · refine ⟨n/210*210+90,by omega,by omega,by omega,?_,?_,?_⟩
    · exact smaller _ 7 (by omega) (by omega) (by omega)
    · exact smaller _ 3 (by omega) (by omega) (by omega)
    · exact smaller _ 5 (by omega) (by omega) (by omega)
  by_cases c3 : n%210 ≤ 114
  · refine ⟨n/210*210+114,by omega,by omega,by omega,?_,?_,?_⟩
    · exact smaller _ 5 (by omega) (by omega) (by omega)
    · exact smaller _ 3 (by omega) (by omega) (by omega)
    · exact smaller _ 7 (by omega) (by omega) (by omega)
  by_cases c4 : n%210 ≤ 200
  · refine ⟨n/210*210+200,by omega,by omega,by omega,?_,?_,?_⟩
    · exact smaller _ 3 (by omega) (by omega) (by omega)
    · exact smaller _ 7 (by omega) (by omega) (by omega)
    · exact smaller _ 5 (by omega) (by omega) (by omega)
  refine ⟨n/210*210+214,by omega,by omega,by omega,?_,?_,?_⟩
  · exact smaller _ 5 (by omega) (by omega) (by omega)
  · exact smaller _ 7 (by omega) (by omega) (by omega)
  · exact smaller _ 3 (by omega) (by omega) (by omega)

/-- No more than 46 consecutive successful rows are possible above 98. -/
theorem unavoidable {n : ℕ} (h : Valid n) (large : 100 ≤ n) :
    ∃ j, n ≤ j ∧ j ≤ n+92 ∧ j%2=0 ∧ ¬ (rest j).Prime := by
  obtain ⟨m,mn,mx,me,a,b,c⟩ := gap h large
  obtain ⟨pl,pp,pu,_,_,_⟩ :=
    choice (show Valid (m+8) from ⟨by omega,by omega⟩)
  have less : pick (m+8) < m := by
    have odd := pp.eq_two_or_odd
    by_contra neg
    have which : pick (m+8)=m+1 ∨ pick (m+8)=m+3 ∨ pick (m+8)=m+5 := by omega
    rcases which with e|e|e <;> rw [e] at pp <;> contradiction
  have same (j : ℕ) (lo : m+4 ≤ j) (hi : j ≤ m+8) (par : j%2=0) :
      pick j = pick (m+8) := by
    obtain ⟨_,jp,ju,_⟩ := choice (show Valid j from ⟨by omega,par⟩)
    exact le_antisymm (maximal jp (by omega)) (maximal pp (by omega))
  have avoid (j : ℕ) (lo : m+4 ≤ j) (hi : j ≤ m+8) (par : j%2=0)
      (jp : (rest j).Prime) : (j-pick (m+8))%3 ≠ 0 := by
    unfold rest at jp
    rw [same j lo hi par] at jp
    intro e
    exact (Nat.prime_def_lt'.mp jp).2 3 (by omega) (by omega) (Nat.dvd_of_mod_eq_zero e)
  by_contra! miss
  have good (j : ℕ) (lo : m+4 ≤ j) (hi : j ≤ m+8) (par : j%2=0) :=
    avoid j lo hi par (miss j (by omega) (by omega) par)
  have f := good (m+4) (by omega) (by omega) (by omega)
  have g := good (m+6) (by omega) (by omega) (by omega)
  have k := good (m+8) (by omega) (by omega) (by omega)
  let x := m+4-pick (m+8)
  change x%3 ≠ 0 at f
  rw [show m+6-pick (m+8) = x+2 by unfold x;omega,Nat.add_mod] at g
  rw [show m+8-pick (m+8) = x+4 by unfold x;omega,Nat.add_mod] at k
  have which : x%3=1 ∨ x%3=2 := by omega
  rcases which with e|e
  · rw [e] at g; exact g rfl
  · rw [e] at k; exact k rfl

theorem descent {n : ℕ} (h : Valid n) (large : 100 ≤ n) :
    ∃ i, i ≤ 47 ∧ rowNext^[i] n < n := by
  obtain ⟨j,lo,hi,par,np⟩ := unavoidable h large
  by_contra! neg
  have walk (i : ℕ) (u : i ≤ 47) : rowNext^[i] n=n+2*i := by
    induction i with
    | zero => simp
    | succ i ih =>
      have step := ih (by omega)
      have here := iterValid h i
      have le := backBound here
      have low := neg (i+1) u
      rw [Function.iterate_succ_apply'] at low ⊢
      rw [step,rowNext] at low ⊢
      rw [step] at le
      split <;> rename_i test
      · omega
      · rw [ite_eq_right test] at low
        omega
  have ev := h.2
  let t := (j-n)/2
  have eq : j=n+2*t := by unfold t; omega
  have small : t ≤ 46 := by omega
  have w := walk (t+1) (by omega)
  rw [Function.iterate_succ_apply',walk t (by omega),←eq,rowNext,ite_eq_right np] at w
  have := backBound (show Valid j from ⟨by omega,par⟩)
  omega

theorem before98 {n : ℕ} (h : Valid n) (i : ℕ) (u : n+2*i ≤ 98) :
    rowNext^[i] n=n+2*i := by
  induction i with
  | zero => simp
  | succ i ih =>
    have here := iterValid h i
    have e := ih (by omega)
    rw [Function.iterate_succ_apply',rowNext,ite_eq_left (smallStep here (by omega)),e]
    omega

theorem attract {n : ℕ} (h : Valid n) :
    ∃ i, i ≤ 47*n ∧ rowNext^[i] n = 10 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    have ev := h.2
    have big := h.1
    by_cases lg : 100 ≤ n
    · obtain ⟨i,small,less⟩ := descent h lg
      obtain ⟨k,ku,ke⟩ := ih _ less (iterValid h i)
      exact ⟨k+i,by omega,by rw [Function.iterate_add_apply,ke]⟩
    · let t := (98-n)/2
      have eq : n+2*t = 98 := by unfold t; omega
      refine ⟨t+1,by omega,?_⟩
      rw [Function.iterate_succ_apply',before98 h t (by omega),eq]
      exact special.2.2.2

end TM102.EJ
#print axioms TM102.EJ.attract
