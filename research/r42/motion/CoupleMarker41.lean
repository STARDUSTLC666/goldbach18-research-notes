import CoupleWall41
import RoomPigeon
/-! The marker lies four cells beyond the last site of the right
discrepancy triple. It removes that discrepancy and introduces one
four cells farther right. All these assertions concern the actual tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3900000
namespace New18.Room.Flow41
open Rotor34 Head Contact36 Orbit31 Mark33 Flow33
variable {k t i a b d : ℕ} {z : ℤ}

def codeCell (k i : ℕ) (z : ℤ) := absolute (Line35.trial k) i z

lemma exterior (h : Broken k) (u : 3*(k:ℤ)+7<z) (i : ℕ) : square i z=false := by
  have y : ∀ t< i, z≠drift fullBlank t := by
    intro t _
    rw [blank_drift]
    have := h.ceiling t;omega
  exact untouched z y

lemma marker (h : Broken k) (t : ℕ) (z : ℤ) :
    codeCell k t z=if z=3*(k:ℤ)+10 then true else square t z := by
  have r := splice_run fullBlank (3*(k:ℤ)+10) Mark33.one t (by
    intro j _
    rw [blank_drift]
    have := h.ceiling j;omega)
  rw [codeCell,Line35.trial,single,absolute,r.1,r.2]
  by_cases y : z=3*(k:ℤ)+10
  · simp [splice,y,Mark33.one]
  by_cases f : z<3*(k:ℤ)+10
  · simp only [splice,ite_eq_right (show ¬3*(k:ℤ)+10-drift fullBlank t≤z-drift fullBlank t
      by omega),ite_eq_right y]
    rfl
  rw [ite_eq_right y,exterior h (by omega)]
  simp [splice,Mark33.one,show 3*(k:ℤ)+10≤z by omega,show z-(3*k+10)≠0 by omega]

lemma high_blank (h : Broken k) (t : ℕ) : square t (3*k+7:ℤ)=false := by
  obtain ⟨u,_,_,_,_,w⟩ := Flow40.last_event h
  induction t with
  | zero => rfl
  | succ t ih =>
    unfold square at *
    rw [write,blank_drift]
    by_cases e : pos t=3*k+7
    swap
    · rw [ite_eq_right (Ne.symm e),ih]
    rw [ite_eq_left e.symm,full_run]
    have v := w (t+1+u) (by omega)
    rw [Contact36.join,journal,ite_eq_left (show shift blank t=3*k+7 from e)] at v
    have g : token (run step blank t)∈echo (Flow39.volume k) := by
      rw [←v];simp
    obtain ⟨r,s⟩ := Prod.mk.inj (List.mem_replicate.mp g).2
    simp only [Motion.code,readout,cell_middle,r,s];rfl

lemma Copy.boundary (s : Copy k a b d) (h : Broken k) (e : i≤d) :
    square (a+i) (3*k+6:ℤ)=true := by
  have y := (s.difference i e (3*k+6:ℤ)).mpr (by unfold triples;omega)
  rw [exterior h (z:=3*k+6+4) (by omega)] at y
  exact Bool.eq_true_of_not_eq_false y

theorem Copy.ten (s : Copy k a b d) (h : Broken k) (e : i≤d) :
    codeCell k (a+i) (3*k+6:ℤ)=true ∧ codeCell k (a+i) (3*k+7:ℤ)=false := by
  rw [marker h,marker h,ite_eq_right (by omega : 3*(k:ℤ)+6≠3*k+10),
    ite_eq_right (by omega : 3*(k:ℤ)+7≠3*k+10),s.boundary h e,high_blank h]
  exact ⟨rfl,rfl⟩

theorem Copy.marker_mask (s : Copy k a b d) (h : Broken k) (e : i≤d) (z : ℤ) :
    codeCell k (a+i) z≠codeCell k (b+i) (z+4) ↔
    ((k:ℤ)-4≤z ∧ z≤k-2) ∨ (3*(k:ℤ)+4≤z ∧ z≤3*k+5) ∨ z=3*k+10 := by
  rw [marker h,marker h]
  by_cases r : z=3*k+10
  · rw [ite_eq_left r,ite_eq_right (by omega : z+4≠3*k+10),exterior h (by omega)]
    exact iff_of_true (by decide) (.inr (.inr r))
  by_cases v : z+4=3*k+10
  · rw [ite_eq_right r,ite_eq_left v,show z=3*k+6 by omega,s.boundary h e]
    simp;omega
  rw [ite_eq_right r,ite_eq_right v,s.difference i e,triples]
  omega

end New18.Room.Flow41
#print axioms New18.Room.Flow41.high_blank
#print axioms New18.Room.Flow41.Copy.ten
#print axioms New18.Room.Flow41.Copy.marker_mask
