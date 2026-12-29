import PhaseRows
/-! A conditional row theorem for the prepared (3,3) input and later rows.
Both return hypotheses are explicit, and the empty-tape initializer is external. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Phase
variable {f : Free} {n p q : ℕ}

def Has (n : ℕ) := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n

theorem advance (left : LeftReturn f) (right : RightReturn f) (hq : 3≤q)
    (he : 2∣p+q) (yes : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=p+q ∧ a≤p)
    (l r : Bits) :
    Run1 (table f) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases ok : p.Prime ∧ q.Prime
    · exact rise left ok.1 ok.2 hq he l r
    obtain ⟨a,b,ha,hb,e,m⟩ := yes
    have hp := ha.two_le
    have small : a≤p-1 := by
      by_contra! large
      exact ok ⟨(show a=p by omega) ▸ ha,(show b=q by omega) ▸ hb⟩
    have eq : p-1+(q+1)=p+q := by omega
    have g := ih (p-1) (by omega) (q:=q+1) (by omega) (by rw [eq];exact he)
      ⟨a,b,ha,hb,e.trans eq.symm,small⟩
    rw [eq] at g
    exact (reject left right (show 2≤p by omega) (show 2≤q by omega) ok l _).trans_run1 g

theorem rowOK (left : LeftReturn f) (right : RightReturn f) (hn : 6≤n) (he : 2∣n)
    (yes : Has n) (l r : Bits) :
    Run1 (table f) (point (n-3) 3 l (false::false::r)) (point (n-1) 3 l r) := by
  obtain ⟨a,b,ha,hb,e⟩ := yes
  have eq : n-3+3=n := by omega
  have u : ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n-3+3 ∧ a≤n-3 := by
    by_cases big : 3≤b
    · exact ⟨a,b,ha,hb,by omega,by omega⟩
    exact ⟨b,a,hb,ha,by omega,by omega⟩
  have g := advance left right (show 3≤3 by decide) (p:=n-3) (by rw [eq];exact he) u l r
  rw [eq] at g
  exact g

theorem finish (left : LeftReturn f) (right : RightReturn f) (hp : 1≤p) (hq : 3≤q)
    (bad : ¬Has (p+q)) (l r : Bits) :
    Run (table f) (point p q l r) (point 1 (p+q-1) l r) := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases stop : p=1
    · subst p
      rw [show 1+q-1=q by omega]
      exact Run.refl _
    have eq : p-1+(q+1)=p+q := by omega
    have g := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) (by rw [eq];exact bad)
    rw [eq] at g
    exact (reject left right (show 2≤p by omega) (show 2≤q by omega)
      (fun h => bad ⟨p,q,h.1,h.2,rfl⟩) l r).trans g

theorem rowBad (left : LeftReturn f) (right : RightReturn f) (hn : 6≤n)
    (bad : ¬Has n) (l r : Bits) :
    ∃ t z, 0<t ∧ run (table f) (view (point (n-3) 3 l r)) t=some z ∧
      step (table f) z=none ∧ z.1=4 ∧ z.2 0=true := by
  have eq : n-3+3=n := by omega
  obtain ⟨t,g⟩ := finish left right (show 1≤n-3 by omega) (show 3≤3 by decide)
    (by rw [eq];exact bad) l r
  obtain ⟨x,h,stop,s,b,_⟩ := exhausted f _ l r
  exact ⟨t+1,view x,by omega,iterate_sound (g.plus h),stop,s,b⟩

end TM17.Phase
#print axioms TM17.Phase.rowOK
#print axioms TM17.Phase.rowBad
