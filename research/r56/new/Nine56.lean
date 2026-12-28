import TailDefs56
/-! Eight mandatory answers leave exactly three possible periods. -/
set_option autoImplicit false
set_option maxHeartbeats 3300000
namespace Goldbach18.Port56Tail
open Port56
variable {f : Plug} {k i j q : ℕ}

def Nine (f : Plug) := ∀ q, 2≤q → q≤9 → RightAtTwo f q

theorem signatures : ∀ i j : Fin 8, i<j →
    (j.val=7 ∧ (i.val=2 ∨ i.val=4 ∨ i.val=6)) ∨ ∃ t : Fin 6,
    j.val+t.val+2≤9 ∧ ¬((i.val+t.val+2).Prime ↔ (j.val+t.val+2).Prime) := by
  decide +kernel

theorem collide (d : Reader f k) (h : Nine f) (lt : i<j) (hi : j≤7)
    (e : d.slot i=d.slot j) : j=7 ∧ (i=2 ∨ i=4 ∨ i=6) := by
  rcases signatures ⟨i,by omega⟩ ⟨j,by omega⟩ lt with he|⟨t,m,bad⟩
  · exact he
  change j+t.val+2≤9 at m
  exact (bad (d.distinguish 9 h i j e t (by omega) m)).elim

theorem lock (d : Reader f k) (hk : k≤7) (h : Nine f) :
    k=7 ∧ (d.slot 2=d.slot 7 ∨ d.slot 4=d.slot 7 ∨ d.slot 6=d.slot 7) := by
  obtain ⟨i,j,lt,le,e⟩ := d.collision
  obtain ⟨a,b⟩ := collide d h lt (by omega) e
  subst j
  refine ⟨by omega,?_⟩
  rcases b with rfl|rfl|rfl <;> simp [e]

theorem caught (d : Reader f k) (h : Nine f) (lo : 2≤q) (hi : q≤9) :
    d.language q ↔ q.Prime := by
  have two := (((d.test.exact (q:=2) le_rfl).mp (h 2 le_rfl (by decide))).mpr Nat.prime_two).1
  have e := (d.test.exact lo).mp (h q lo hi)
  simpa only [two,true_and] using e

theorem at_tail (d : Reader f k) (hi : i<7) (e : d.slot i=d.slot 7) {a : ℕ} (ha : i≤a) :
    d.slot a=d.slot (i+(a-i)%(7-i)) := by
  have z := d.repeat_at e hi (Nat.le_add_right i ((a-i)%(7-i))) ((a-i)/(7-i))
  rw [Nat.add_assoc,Nat.mul_comm ((a-i)/(7-i)),Nat.mod_add_div,Nat.add_sub_of_le ha] at z
  exact z.symm

theorem base (d : Reader f k) (h : Nine f) (hi : i<7) :
    d.take (d.slot i)=true ↔ i=0 ∨ i=1 ∨ i=3 ∨ i=5 := by
  have e := caught d h (q:=i+2) (by omega) (by omega)
  simp only [Reader.language,Nat.add_sub_cancel] at e
  rw [e]
  interval_cases i <;> decide +kernel

end Goldbach18.Port56Tail
#print axioms Goldbach18.Port56Tail.lock
#print axioms Goldbach18.Port56Tail.at_tail
#print axioms Goldbach18.Port56Tail.base
