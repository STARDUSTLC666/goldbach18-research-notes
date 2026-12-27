import C41Forbid
namespace Goldbach18F12.Clean34.Low41
open Boot37 Ctrl38 Room39 Blank40
variable {k : ℕ} {M : Machine k} {X Y z β : Fin k} {b r : Bool}
variable (c : Fresh12Clean M)

theorem ten_impossible (S : Setting c X Y z)
    (boot : reaches M (β,fun _ => false) (pair c.qO 2 2)) : False := by
  obtain ⟨b,r,e⟩ := S.entry
  obtain ⟨a,d,s,x⟩ := X_active c S.leg e
  have no : ¬Active M c.qO z β Y false := by
    intro h
    obtain ⟨_,_,_,g⟩ := h.perform
    rw [S.dead] at g
    contradiction
  obtain ⟨rfl,rfl,ten⟩ := ten_choices c S.leg boot e x S.n S.y no
  rcases ten with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩|⟨rfl,sP⟩
  · exact banLA c S boot e x
  · exact banLK c S boot e x
  rcases sP with rfl|rfl|rfl|rfl
  · cases r
    · exact banRP c S boot e x
    · exact banLP c S boot e x
  · cases r
    · exact banRX c S boot e x
    · exact banLX c S boot e x
  · cases r
    · exact banRY c S boot e x
    · exact banLY c S boot e x
  · cases r
    · exact banRZ c S boot e x
    · exact banLZ c S boot e x

variable (leg : Legal c z) (boot : reaches M (β,fun _ => false) (pair c.qO 2 2))
variable (n : k ≤ 15) (e : act M c.qO false = some (b,r,X)) (y : ExtraState c X z Y)
include leg boot n e y

/-- Unbounded genuine paths must use the second exterior zero action. -/
theorem must_Y0 : Active M c.qO z β Y false := by
  classical
  by_contra no
  let d := renamed c id (models_id c z β)
  have life : Legal d z := sim_legal c id (models_id c z β) leg
  have go : reaches (trimmed c z β) (β,fun _ => false) (pair d.qO 2 2) :=
    sim_hit c id (models_id c z β) (.inl ⟨rfl,rfl⟩) boot
  have o := models_id c z β c.qO false (.inr (three_active c leg β e).1)
  rw [e] at o
  have absent : ¬Need c z β Y false :=
    fun u => no (free_of_reserved c (fun h => y (List.mem_cons_of_mem _ h)) u)
  have dead : act (trimmed c z β) Y false = none := by simp [act,trimmed,absent]
  have S : Setting d X Y z := ⟨life,n,⟨b,r,o⟩,y,dead⟩
  exact ten_impossible d S go

theorem required :
    Active M c.qO z β c.qO false ∧ Active M c.qO z β c.qP true ∧
    Active M c.qO z β X false ∧ Active M c.qO z β Y false ∧
    ((FromPair c z X true ∧ FromPair c z Y true) ∨
     (FromPair c z X true ∧ FromPair c z z true) ∨
     (FromPair c z Y true ∧ FromPair c z z true)) := by
  obtain ⟨o,p,x⟩ := three_active c leg β e
  exact ⟨o,p,x,must_Y0 c leg boot n e y,(five_on_pairs c leg n e y).2.2.2⟩

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.ten_impossible
#print axioms Goldbach18F12.Clean34.Low41.must_Y0
#print axioms Goldbach18F12.Clean34.Low41.required
