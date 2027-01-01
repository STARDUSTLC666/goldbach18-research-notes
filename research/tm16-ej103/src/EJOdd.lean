import EJEscape
/-! The second attractor, for odd input sums. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM102.EJ
open ZeroStart

theorem up {n : ℕ} (l : Bits) (h : 5 ≤ n) (good : (rest n).Prime) :
    ZeroStart.Path step (row n l) (row (n+2) l) := by
  have a := travel n l h
  rw [rowNext,history,ite_eq_left good,ite_eq_left good] at a
  exact a

theorem eleven (l : Bits) : ZeroStart.Path step (row 11 l) (row 5 (block 6 l)) := by
  have a := travel 11 l (by omega)
  have h : rowNext 11=5 ∧ ¬(rest 11).Prime ∧ pick 11=7 := by decide +kernel
  rw [h.1,history,ite_eq_right h.2.1,h.2.2] at a
  exact a

theorem nine (l : Bits) : ZeroStart.Path step (row 9 l) (row 5 (block 6 l)) :=
  (up (n:=9) l (by omega) (by decide +kernel)).trans (eleven l)

theorem seven (l : Bits) : ZeroStart.Path step (row 7 l) (row 5 (block 6 l)) :=
  (up (n:=7) l (by omega) (by decide +kernel)).trans (nine l)

theorem oddLap : Lap 5 6 :=
  fun l => (up (n:=5) l (by omega) (by decide +kernel)).trans (seven l)

theorem onlyTwo {n : ℕ} (h : 9 ≤ n) (odd : n%2=1) (good : (rest n).Prime) :
    (n-2).Prime := by
  obtain ⟨lo,pr,hi⟩ := capChoice n (by omega)
  have par := pr.eq_two_or_odd
  have r := good.eq_two_or_odd
  unfold rest at r
  rw [show n-2=pick n by omega]
  exact pr

theorem oddTriplet {n : ℕ} (h : 9 ≤ n) (odd : n%2=1) (a : (rest n).Prime)
    (b : (rest (n+2)).Prime) (c : (rest (n+4)).Prime) : False := by
  have p := onlyTwo h odd a
  have q := onlyTwo (n:=n+2) (by omega) (by omega) b
  have r := onlyTwo (n:=n+4) (by omega) (by omega) c
  have no (x : ℕ) (hx : 3 < x) (pr : x.Prime) (d : x%3=0) : False :=
    (Nat.prime_def_lt'.mp pr).2 3 (by omega) hx (Nat.dvd_of_mod_eq_zero d)
  have cases3 : (n-2)%3=0 ∨ (n-2)%3=1 ∨ (n-2)%3=2 := by omega
  rcases cases3 with e|e|e
  · exact no _ (by omega) p e
  · exact no _ (by omega) q (by rw [show n+2-2=n-2+2 by omega,Nat.add_mod,e])
  · exact no _ (by omega) r (by rw [show n+4-2=n-2+4 by omega,Nat.add_mod,e])

theorem oddAbsorbed (n : ℕ) (l : Bits) (h : 5 ≤ n) (odd : n%2=1) :
    ∃ r, ZeroStart.Path step (row n l) (row 5 r) := by
  induction n using Nat.strongRecOn generalizing l with
  | ind n ih =>
    by_cases sm : n < 9
    · have : n=5 ∨ n=7 := by omega
      rcases this with rfl|rfl
      · exact ⟨_,ZeroStart.Path.refl _ _⟩
      · exact ⟨_,seven l⟩
    have fall (j : ℕ) (lo : n ≤ j) (hi : j ≤ n+4) (par : j%2=1)
        (bad : ¬(rest j).Prime) (p : ZeroStart.Path step (row n l) (row j l)) :
        ∃ r, ZeroStart.Path step (row n l) (row 5 r) := by
      have bound : 7 ≤ pick j := maximal (by decide) (by omega)
      have small : rowNext j < n := by rw [rowNext,ite_eq_right bad,rest];omega
      have size : 5 ≤ rowNext j ∧ rowNext j%2=j%2 := fromBound j j (by omega) le_rfl
      obtain ⟨r,e⟩ := ih _ small (history j l) size.1 (by omega)
      exact ⟨_,(p.trans (travel j l (by omega))).trans e⟩
    by_cases a : (rest n).Prime
    · have p := up l h a
      by_cases b : (rest (n+2)).Prime
      · have r := p.trans (up l (by omega) b)
        exact fall (n+4) (by omega) (by omega) (by omega)
          (fun c => oddTriplet (by omega) odd a b c) r
      · exact fall (n+2) (by omega) (by omega) (by omega) b p
    · exact fall n le_rfl (by omega) odd a (ZeroStart.Path.refl _ _)

end TM102.EJ
#print axioms TM102.EJ.oddAbsorbed
#print axioms TM102.EJ.oddLap
