import RecoverExit
/-! A row starting at (n−2,2) cannot miss a witness (p,q) with q<11
or with p+2 composite. For a missed row, *all* decompositions must
therefore consist of lower members of two twin prime pairs. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Recover
open Split (testTime mark)
variable (q0 : Slot) (l r : Bits) {n a b p u k : ℕ}

def Found (s : ℕ) (x : Tape 17) : Prop :=
  ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=s ∧ Run1 (table q0) x (report i j l r)

def beginRow (s : ℕ) := entry (s-2) 2 0 l (false::false::r)
def SolvedRow (s : ℕ) := Found q0 l r s (beginRow l r s)

theorem foundBefore {x y : Tape 17} {t : ℕ} (h : Go (table q0) t x y)
    (g : Found q0 l r n y) : Found q0 l r n x := by
  obtain ⟨i,j,pi,pj,e,yes⟩ := g
  exact ⟨i,j,pi,pj,e,(Run.ofGo h).trans_run1 yes⟩

theorem clearTo (pa : a.Prime) (pb : b.Prime) (a3 : 3≤a) (even : (a+b)%2=0)
    (safe : b<11 ∨ ¬(a+2).Prime) (large : a≤p) (eq : p+(u+k)=a+b)
    (one : 1≤u) (two : 2≤u+k) (sparse : u=1 → (p+2).Prime ∧ 11≤u+k) :
    Found q0 l r (a+b) (entry p u k l (false::false::r)) := by
  induction p using Nat.strong_induction_on generalizing u k with
  | ind p ih =>
    by_cases prime : p.Prime
    · by_cases full : 2≤u ∧ Nat.Prime (u+k)
      · exact ⟨p,u+k,prime,full.2,eq,Run1.ofGo (by omega) (win q0 prime full.1 full.2 l r)⟩
      have strict : a<p := by
        by_contra! le
        obtain rfl : p=a := by omega
        rw [show u+k=b by omega] at full
        have := sparse (by by_contra h;exact full ⟨by omega,pb⟩)
        rcases safe with low|bad
        · omega
        · exact bad this.1
      have z := prime.eq_two_or_odd
      have e := pa.eq_two_or_odd
      have bound : a≤p-2 := by omega
      have fallback : 9≤u+k := by
        by_cases tiny : u=1
        · exact le_trans (by decide : 9≤11) (sparse tiny).2
        by_contra! lo
        obtain h|h|h : u+k=3 ∨ u+k=5 ∨ u+k=7 := by omega
        all_goals exact full ⟨by omega,by rw [h];decide⟩
      have g := ih (p-2) (by omega) (u:=1) (k:=u+k+1) bound (by omega)
        (by decide) (by omega) (fun _ => ⟨by rwa [show p-2+2=p by omega],by omega⟩)
      by_cases tiny : u=1
      · subst u
        rw [show 1+k+1=k+2 by omega] at g
        exact foundBefore q0 l r (thin q0 prime (by omega) (by omega) _ _) g
      exact foundBefore q0 l r (right q0 prime (by omega) (by omega)
        (fun h => full ⟨by omega,h⟩) _ _) g
    have strict : a<p := lt_of_le_of_ne large (by rintro rfl;contradiction)
    have g := ih (p-1) (by omega) (u:=u+1) (k:=k) (by omega) (by omega)
      (by omega) (by omega) (by intros;omega)
    exact foundBefore q0 l r (left q0 (by omega) prime _ _ _ _) g

theorem covered (pa : a.Prime) (pb : b.Prime) (a3 : 3≤a) (even : (a+b)%2=0)
    (safe : b<11 ∨ ¬(a+2).Prime) : SolvedRow q0 l r (a+b) := by
  have t := pb.two_le
  exact clearTo q0 l r pa pb a3 even safe (p:=a+b-2) (u:=2) (k:=0)
    (by omega) (by omega) (by decide) (by decide) (by intros;omega)

end TM17.Recover
#print axioms TM17.Recover.clearTo
#print axioms TM17.Recover.covered

