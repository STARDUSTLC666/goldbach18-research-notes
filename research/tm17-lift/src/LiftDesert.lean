import LiftRows
import CapGap
/-! Long strings of successive even rows with no double-prime exit
on the actual all-zero orbit of Lift17. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.Lift

/-- A certificate here means a double prime at one of the proved
sampling times. This is a property of this controller's search. -/
def Certified (n : ℕ) : Prop :=
  ∃ i, (atIndex i).total=n ∧ (atIndex i).p.Prime ∧ (atIndex i).q.Prime

/-- If an entry has left operand at least the prime p, no transition
ever takes the left operand below p. -/
theorem floorStep {p i : ℕ} (hp : p.Prime) (lo : p ≤ (atIndex i).p) :
    p ≤ (atIndex (i+1)).p := by
  obtain ⟨_,_,hq⟩ := (timeline i).1
  rw [atIndex,Frame.next]
  split
  · split
    · simp only [Frame.total];omega
    · obtain ⟨_,ht⟩ := Frame.bounds hq (by assumption)
      simp only [Frame.total];omega
  · have ne : p ≠ (atIndex i).p := by
      rintro e
      rw [e] at hp
      contradiction
    change p ≤ (atIndex i).p-1
    omega

theorem totals : Monotone (fun i => (atIndex i).total) := by
  apply monotone_nat_of_le_succ
  intro i
  change (atIndex i).total ≤ (atIndex (i+1)).total
  rw [jump]
  omega

theorem floorAfter {n p j : ℕ} (hp : p.Prime) (le : p+1 ≤ n) (ok : Certified n)
    (gt : n < (atIndex j).total) : p ≤ (atIndex j).p := by
  obtain ⟨i,hi,a,b⟩ := ok
  have ij : i+1 ≤ j := by
    by_contra! small
    have cmp : (atIndex j).total ≤ (atIndex i).total := totals (by omega)
    omega
  have base : p ≤ (atIndex (i+1)).p := by
    rw [atIndex,Frame.next,ite_eq_left a,ite_eq_left b]
    change p ≤ (atIndex i).total-1
    omega
  clear gt
  induction j, ij using Nat.le_induction with
  | base => exact base
  | succ j _ ih => exact floorStep hp ih

theorem lonely {n p u width : ℕ} (h : Cap.Gap p width) (le : p+1 ≤ n)
    (ok : Certified n) (gt : n < p+u) (hi : u ≤ width) (bad : ¬ u.Prime) :
    ¬ Certified (p+u) := by
  rintro ⟨j,eq,a,b⟩
  have lower := floorAfter (j:=j) h.prime le ok (by omega)
  unfold Frame.total at eq
  by_cases e : p=(atIndex j).p
  · rw [show (atIndex j).q=u by omega] at b
    exact bad b
  apply h.successors ((atIndex j).p-p) (by omega) (by omega)
  rwa [show p+((atIndex j).p-p)=(atIndex j).p by omega]

/-- For any length and lower bound there is a block of that many
consecutive even totals, each visited and none certified. -/
theorem noCertificates (length limit : ℕ) :
    ∃ n, limit < n ∧ 10 ≤ n ∧ n%2=0 ∧
      ∀ j, j < length → ¬ Certified (n+2*j) := by
  obtain ⟨c,_,g⟩ := Cap.bigGap (4*length+2) 0
  obtain ⟨p,gt,h⟩ := Cap.bigGap (c+4*length+2) limit
  have a := g.large
  have b := h.large
  have pc := h.congruent 2 (by omega) (by omega)
  have cc := g.congruent 2 (by omega) (by omega)
  by_cases good : ∃ i, i < length ∧ Certified (p+c+2+2*i)
  · obtain ⟨i,lt,ok⟩ := good
    refine ⟨p+c+2+2*length,by omega,by omega,by omega,?_⟩
    intro j small
    let u := c+2+2*length+2*j
    have bad : ¬ u.Prime := by
      have y := g.successors (2+2*length+2*j) (by omega) (by omega)
      rwa [show c+(2+2*length+2*j)=u by unfold u;omega] at y
    rw [show p+c+2+2*length+2*j=p+u by unfold u;omega]
    exact lonely h (by omega) ok (by unfold u;omega) (by unfold u;omega) bad
  · exact ⟨p+c+2,by omega,by omega,by omega,fun j lt yes => good ⟨j,lt,yes⟩⟩

/-- Each of these rows has an actual composite-right transition from
an even total to the following odd total, on the blank tape. -/
theorem missedBlocks (length limit : ℕ) :
    ∃ n, limit < n ∧ 10 ≤ n ∧ n%2=0 ∧ ∀ j, j < length →
    ¬ Certified (n+2*j) ∧ ∃ i,
      run board (blank 0) (clock i)=some (atIndex i).config ∧
      (atIndex i).total=n+2*j ∧ (atIndex i).p.Prime ∧ ¬ (atIndex i).q.Prime ∧
      run board (blank 0) (clock (i+1))=some (atIndex (i+1)).config ∧
      (atIndex (i+1)).total=n+2*j+1 := by
  obtain ⟨n,gt,lo,ev,none⟩ := noCertificates length limit
  refine ⟨n,gt,lo,ev,?_⟩
  intro j lt
  obtain ⟨k,hk,_⟩ := everyEven (n:=n+2*j) (by omega) (by omega)
  obtain ⟨i,_,eq,a⟩ := advancePrime k
  have bad : ¬ (atIndex i).q.Prime := fun b => none j lt ⟨i,eq.trans hk,a,b⟩
  refine ⟨none j lt,i,(timeline i).2,eq.trans hk,a,bad,(timeline (i+1)).2,?_⟩
  rw [jump,ite_eq_left a,ite_eq_right bad,eq,hk]

end TM17.Lift
#print axioms TM17.Lift.floorStep
#print axioms TM17.Lift.lonely
#print axioms TM17.Lift.noCertificates
#print axioms TM17.Lift.missedBlocks
