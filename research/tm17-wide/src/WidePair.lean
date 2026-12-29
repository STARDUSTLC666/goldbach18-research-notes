import WideCore
/-! All arithmetic is performed by the 17-state table. The canonical
entry below has an initial right segment of length one. A rejected
right input always produces this form, even if the old split differed. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Wide
open Cap (entry entry_raw payload gate time Marker)
variable {p q n d a u v : ℕ}

def rejectCost (p q d a : ℕ) := time p d + (q+1) + time q (q-1) + (2*p+q+a+10)

theorem retract (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (bad : ¬q.Prime) (l r : Bits) :
    ∃ a, Marker q (q-1) (a+1) ∧
      Go machine (rejectCost p q d (a+1))
        (entry p d (false::false::l) (payload u v r))
        (entry (p-2) (p-3) (false::l) (payload 0 q (false::r))) := by
  have f := Cap.passPrime control hp lo hi (false::false::l) (payload u v r)
  have g := startRight eq p (false::false::l) r
  obtain ⟨a,m,h⟩ := Cap.rejected control (show q-1<q by omega)
    (by omega) (Cap.full (by omega)) bad (one p (guards l)) r
  have := m.below
  exact ⟨a,m,((f.plus g).plus h).plus
    (restore large (by omega : 1≤a+1) (by omega) l r)⟩

theorem complete (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (bad : ¬q.Prime) (l r : Bits) :
    ∃ a b, Marker q (q-1) (a+1) ∧ Marker (p-2) (p-3) b ∧
      (b=0 ↔ (p-2).Prime) ∧
      Go machine (rejectCost p q d (a+1) + time (p-2) (p-3))
        (entry p d (false::false::l) (payload u v r))
        (gate (p-2) b (false::l) (payload 0 q (false::r))) := by
  obtain ⟨a,m,h⟩ := retract hp large lo hi eq bad l r
  obtain ⟨b,w,g⟩ := Cap.test control (show 1≤p-3 by omega)
    (show p-3<p-2 by omega) (false::l) (payload 0 q (false::r))
  exact ⟨a,b,m,w,w.zero (by omega) (Cap.full (by omega)),h.plus g⟩

theorem fullRight (hp : p.Prime) (large : 5≤p) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (bad : ¬q.Prime) (twin : (p-2).Prime) (l r : Bits) :
    ∃ a b, Marker q (q-1) (a+1) ∧ Marker (q+2) (q+1) b ∧
      (b=0 ↔ (q+2).Prime) ∧
      Go machine (rejectCost p q d (a+1) + time (p-2) (p-3) + (q+3) + time (q+2) (q+1))
        (entry p d (false::false::l) (payload u v r))
        (gate (q+2) b (one (p-2) (false::false::l)) (false::r)) := by
  obtain ⟨a,b,m,_,ok,f⟩ := complete hp large lo hi eq bad l r
  rw [ok.mpr twin] at f
  have g := startRight (show q+2=0+q+2 by omega) (p-2) (false::l) (false::r)
  obtain ⟨c,w,h⟩ := Cap.test control (show 1≤q+1 by omega) (show q+1<q+2 by omega)
    (one (p-2) (false::false::l)) (false::r)
  exact ⟨a,c,m,w,w.zero (by omega) (Cap.full (by omega)),(f.plus g).plus h⟩

def pair (p q : ℕ) := view (entry p (p-1) [] (payload 0 (q-2) []))

theorem padded (hp : 2≤p) (q : ℕ) {l r : Bits} (hl : AllZero l) (hr : AllZero r) :
    view (entry p (p-1) l (payload 0 (q-2) r))=pair p q := by
  unfold pair
  rw [entry_raw (by omega) (by omega),entry_raw (by omega) (by omega)]
  refine Prod.ext rfl ?_
  funext i
  apply Bool.eq_iff_iff.mpr
  have left : ∀ j, (false::l)[j]?.getD false=false := allZero_cons hl
  have right : ∀ j, (false::r)[j]?.getD false=false := allZero_cons hr
  have blank : ∀ j, [false][j]?.getD false=false := allZero_cons allZero_nil
  cases i with
  | negSucc j =>
    change (one (p-1) (false::one (p-(p-1)) (false::l)))[j]?.getD false=true ↔
      (one (p-1) (false::one (p-(p-1)) [false]))[j]?.getD false=true
    rw [show p-(p-1)=1 by omega]
    simp only [one,read_rep]
    generalize j-(p-1)=k
    match k with
    | 0 | 1 => exact Iff.rfl
    | k+2 =>
      change (_ ∨ (_ ∧ (false::l)[k]?.getD false=true)) ↔
        (_ ∨ (_ ∧ [false][k]?.getD false=true))
      rw [left,blank]
  | ofNat j =>
    cases j with
    | zero => exact Iff.rfl
    | succ j =>
      change (payload 0 (q-2) r)[j]?.getD false=true ↔
        (payload 0 (q-2) [])[j]?.getD false=true
      match j with
      | 0 | 1 => exact Iff.rfl
      | k+2 =>
        change (one (q-2) (false::r))[k]?.getD false=true ↔
          (one (q-2) [false])[k]?.getD false=true
        simp only [one,read_rep,right,blank]

theorem back (hp : p.Prime) (large : 5≤p) (hq : 2≤q) (bad : ¬q.Prime) :
    reaches machine (pair p q) (pair (p-2) (q+2)) := by
  obtain ⟨a,_,g⟩ := retract hp large (by omega : 1≤p-1) (by omega)
    (show q=0+(q-2)+2 by omega) bad [] []
  have r := iterate_sound g
  have y := padded (show 2≤p-2 by omega) (q+2) (allZero_cons allZero_nil)
    (allZero_cons allZero_nil)
  rw [Nat.add_sub_cancel, show p-2-1=p-3 by omega] at y
  rw [padded (show 2≤p by omega) q (allZero_cons (allZero_cons allZero_nil)) allZero_nil,y] at r
  exact ⟨_,by unfold rejectCost;omega,r⟩

theorem rise (hp : 2≤p) (bad : ¬p.Prime) (q : ℕ) :
    reaches machine (pair p q) (pair (p+1) q) := by
  obtain ⟨b,m,h⟩ := Cap.rejected control (show p-1<p by omega)
    (by omega) (Cap.full hp) bad [false,false] (payload 0 (q-2) [])
  have := m.below
  have g := iterate_sound (h.plus
    (grow hp (by omega : 1≤b+1) (by omega) [] (payload 0 (q-2) [])))
  have y := padded (show 2≤p+1 by omega) q (allZero_cons allZero_nil) allZero_nil
  rw [Nat.add_sub_cancel] at y
  rw [padded hp q (allZero_cons (allZero_cons allZero_nil)) allZero_nil,y] at g
  exact ⟨_,by omega,g⟩

end TM17.Wide
#print axioms TM17.Wide.retract
#print axioms TM17.Wide.complete
#print axioms TM17.Wide.fullRight
#print axioms TM17.Wide.padded
#print axioms TM17.Wide.back
#print axioms TM17.Wide.rise
