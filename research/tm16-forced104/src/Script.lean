import Actions
import Witness
/-! Every sample occurs in the actual common blank prefix. Prove also
that the assembled word, with the intervening gaps, is emitted. -/
set_option autoImplicit false
set_option maxHeartbeats 80000000
set_option maxRecDepth 170000
namespace Cut104
open ZeroStart
variable {σ : Type} {p : Rules σ}

def followsList (m : Rules σ) (x : Zipper σ) : Word → Bool
  | [] => true
  | a::l =>
    match m x.state (front x.fore) with
    | none => false
    | some (w,d,q) => ((w==a.1) && (d==a.2)) &&
        followsList m (swing x.back x.fore (w,d,q)) l

theorem sound (x : Zipper σ) (l : Word) (h : followsList p x l=true) :
    plays p x.state (cells x.back x.fore) l := by
  induction l generalizing x with
  | nil => exact True.intro
  | cons a l ih =>
    rw [followsList] at h
    cases e : p x.state (front x.fore) with
    | none => simp [e] at h
    | some y =>
      obtain ⟨w,d,q⟩ := y
      simp only [e,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨rfl,rfl⟩,b⟩ := h
      have center : cells x.back x.fore 0 = front x.fore := List.headD_eq_getD.symm
      rw [plays,center]
      refine ⟨q,e,?_⟩
      have mv : shift (cells x.back x.fore) a.1 a.2 =
          cells (swing x.back x.fore (a.1,a.2,q)).back (swing x.back x.fore (a.1,a.2,q)).fore := by
        funext j
        cases a.2
        · exact (move_l _ _ _ _).symm
        · exact (move_r _ _ _ _).symm
      have eq : q = (swing x.back x.fore (a.1,a.2,q)).state := by cases a.2 <;> rfl
      rw [mv]
      have u := ih _ b
      rw [←eq] at u
      exact u

def gap0 : Word := moves ⟨20,185961937886430189670469,0⟩
def gap1 : Word := moves ⟨100,689080668872407672132411907831728943775789383719016064481335752299507119985540350157697902154495941757321505310831035461,0⟩
def gap2 : Word := moves ⟨120,1439947108447548588812442041629894810402020397952955748642257691343548469585592080373523480348455056436161612001162568446481043854175623944811047,0⟩

def whole : Word :=
  moves t00 ++ (gap0 ++ (moves t10 ++ (gap1 ++ (moves t20 ++ (gap2 ++ moves t30)))))

theorem realPrefix : whole.length=2800 ∧
    plays quick 0 (fun _ => false) whole ∧ plays gate 0 (fun _ => false) whole := by
  have q : followsList quick (seed 0) whole=true := by decide +kernel
  have g : followsList gate (seed 0) whole=true := by decide +kernel
  have t : cells [] [] = fun _ => false := by
    funext i
    cases i <;> simp [cells]
  have a := sound _ _ q
  have b := sound _ _ g
  simp only [seed,t] at a b
  exact ⟨by decide +kernel,a,b⟩

end Cut104
#print axioms Cut104.realPrefix
