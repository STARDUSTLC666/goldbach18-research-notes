import DriftEight59
/-! B on the first gap would immediately halt with an extra mark.
A returning walk over ones cannot place B on such a frontier. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Drift59
open Port56 Twin33 Cross48 Seed55 Strip58 Function
variable {g : Plug} {p n : ℕ} {s : Fin 18} {i l h : ℤ}

theorem badGap (pr : Progress g) (hp : 2 ≤ p)
    (w : Line (board g) 0 p 14 0 1 (↑p+1)) : False := by
  let t := (pair (14:Fin 18) p 2).2
  have solid : Solid 0 p t := by
    intro i a b
    simp only [t,pair,decide_eq_true_eq]; omega
  have gap : t (↑p+1) = false := by
    simp only [t,pair,decide_eq_false_iff_not]; omega
  let t' := fun i : ℤ => if i=(p:ℤ)-1 then false else t i
  let u (q : Fin 18) (i : ℤ) : A 18 := ⟨q,i,t⟩
  let v (q : Fin 18) (i : ℤ) : A 18 := ⟨q,i,t'⟩
  have a : Rel (board g) (u 1 (↑p+1)) (u 0 p) := by
    refine ⟨false,false,?_,?_,?_⟩
    · change act (board g) 1 (t (↑p+1))=_
      rw [gap];rfl
    · change (p:ℤ)=p+1+(-1);omega
    intro i
    change t i=if i=↑p+1 then false else t i
    split
    · subst i; exact gap
    rfl
  have b : Rel (board g) (u 0 p) (u 5 (↑p-1)) := by
    refine ⟨true,false,?_,rfl,?_⟩
    · change act (board g) 0 (t p)=_
      rw [solid _ (by omega) le_rfl];rfl
    intro i
    change t i=if i=↑p then true else t i
    split
    · subst i; exact solid _ (by omega) le_rfl
    rfl
  have c : Rel (board g) (u 5 (↑p-1)) (v 14 p) := by
    refine ⟨false,true,?_,?_,fun _ => rfl⟩
    · change act (board g) 5 (t (↑p-1))=_
      rw [solid _ (by omega) (by omega)];rfl
    change (p:ℤ)=p-1+1;omega
  have top : t' p=true := by
    unfold t'; rw [ite_eq_right (by omega),solid _ (by omega) le_rfl]
  have d : Rel (board g) (v 14 p) (v 17 (↑p+1)) := by
    refine ⟨true,true,?_,rfl,?_⟩
    · change act (board g) 14 (t' p)=_
      rw [top];rfl
    intro i
    change t' i=if i=↑p then true else t' i
    split
    · subst i; exact top
    rfl
  let y := Seed55.view (v 17 (↑p+1))
  have traj : Goes (board g) (pair 14 p 2) y := by
    have start : Seed55.view (u 14 0)=pair 14 p 2 := by simp [Seed55.view,u,t,pair]
    rw [←start]
    exact ((((w.walk solid).trans ⟨1,a.act_eq⟩).trans ⟨1,b.act_eq⟩).trans
      ⟨1,c.act_eq⟩).trans ⟨1,d.act_eq⟩
  have stop : step (board g) y=none := by
    have z : y.2 0=false := by
      change t' (0+(↑p+1))=false
      unfold t';rw [zero_add,ite_eq_right (by omega),gap]
    unfold step
    simp only [z,Bool.false_eq_true,ite_false]
    rfl
  obtain ⟨_,runY⟩ := traj
  obtain ⟨w,e⟩ := pr.finish (by omega) le_rfl runY stop
  have z := congrFun (congrArg Prod.snd e) (-3)
  have bit : y.2 (-3) = true := by
    change t' (-3+(↑p+1))=true
    unfold t';rw [ite_eq_right (by omega),solid _ (by omega) (by omega)]
  rw [bit] at z
  simp [output] at z

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.badGap
