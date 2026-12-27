import LitCert42
/-! Consequence for boot from qL and a single one immediately to the right. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace Goldbach18.Mirror41.Shift
variable {k : ℕ} {M : Machine k} (s : Shift M)
namespace Lit

theorem connector (hi : s.bi=false) (hj : s.bj=false) (links : s.familyLinks) :
    Segment s (if act M s.w false=some (false,false,s.v) then 6 else 4)
      (decoded s middle) (decoded s after) := by
  have fast (r : Fin k) (e : act M s.w false=some (true,false,r)) :
      (if act M s.w false=some (false,false,s.v) then 6 else 4)=4 := by
    rw [e];simp
  rcases links with ⟨u,w|w⟩|⟨u,w|w⟩
  · rw [ite_eq_left w]
    exact sound (valid s hi hj (u:=some (false,false,16)) (w:=some (false,false,16)) u w) long_V
  · rw [fast _ w]
    exact sound (valid s hi hj (u:=some (false,false,16)) (w:=some (true,false,17)) u w) short_V
  · rw [fast _ w]
    exact sound (valid s hi hj (u:=some (false,false,17)) (w:=some (true,false,16)) u w) short_WV
  rw [fast _ w]
  exact sound (valid s hi hj (u:=some (false,false,17)) (w:=some (true,false,17)) u w) short_WW

theorem chain (hi : s.bi=false) (hj : s.bj=false) (links : s.familyLinks) :
    Segment s (if act M s.w false=some (false,false,s.v) then 964 else 962)
      (seed s.qL 1) (pair s.qO 8 2) := by
  have ok := valid s hi hj (u:=none) (w:=none) trivial trivial
  have v := ((sound ok first).join (connector s hi hj links)).join (sound ok last)
  rw [starts,ends] at v
  split <;> rename_i g
  · rwa [ite_eq_left g] at v
  rwa [ite_eq_right g] at v

theorem distinct (q : Fin k) : pair q 8 2 ≠ pair q 2 2 := by
  intro h
  have p := congrArg (fun b : Config k => b.2 3) h
  change true=false at p
  contradiction
end Lit

theorem seed_trace (hi : s.bi=false) (hj : s.bj=false) (links : s.familyLinks) :
    let n := if act M s.w false=some (false,false,s.v) then 964 else 962
    run M (seed s.qL 1) n=some (pair s.qO 8 2) ∧
      ∀ i≤n, run M (seed s.qL 1) i≠some (pair s.qO 2 2) := by
  have f := Lit.chain s hi hj links
  refine ⟨f.1,?_⟩
  intro i l
  rcases lt_or_eq_of_le l with g|g
  · exact f.2 i g
  rw [g,f.1]
  exact fun e => Lit.distinct _ (Option.some.inj e)

theorem seed_to_eight (hi : s.bi=false) (hj : s.bj=false) (links : s.familyLinks)
    (boot : reaches M (seed s.qL 1) (pair s.qO 2 2)) :
    reaches M (pair s.qO 8 2) (pair s.qO 2 2) := by
  let n := if act M s.w false=some (false,false,s.v) then 964 else 962
  obtain ⟨e,l⟩ := s.seed_trace hi hj links
  change run M (seed s.qL 1) n=some (pair s.qO 8 2) at e
  obtain ⟨m,_,h⟩ := boot
  have g : n < m := lt_of_not_ge fun a => l m a h
  refine ⟨m-n,by omega,?_⟩
  rw [show m=n+(m-n) by omega,run_add,e] at h
  exact h

theorem seed_boot_iff (hi : s.bi=false) (hj : s.bj=false) (links : s.familyLinks) :
    reaches M (seed s.qL 1) (pair s.qO 2 2) ↔
    reaches M (pair s.qO 8 2) (pair s.qO 2 2) := by
  refine ⟨s.seed_to_eight hi hj links,?_⟩
  intro h
  have v : reaches M (seed s.qL 1) (pair s.qO 8 2) :=
    ⟨_,by split <;> decide,(s.seed_trace hi hj links).1⟩
  exact v.trans h

end Goldbach18.Mirror41.Shift
#print axioms Goldbach18.Mirror41.Shift.seed_trace
#print axioms Goldbach18.Mirror41.Shift.seed_to_eight
#print axioms Goldbach18.Mirror41.Shift.seed_boot_iff
