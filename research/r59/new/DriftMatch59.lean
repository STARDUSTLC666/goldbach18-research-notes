import DriftReal59
/-! The exact menu of simultaneous stretch lengths for the progressing
board family. Optimality concerns the method using every cycle, including
cycles unreachable on the measured trace. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace Goldbach18.Drift59
open Port56 Function Powers58 Finset
variable {g : Plug} {T : Finset ℕ}

theorem menu (h : Progress g) :
    Compatible (board g) 7 ∨ Compatible (board g) 10 ∨ Compatible (board g) 12 := by
  have p : strides (board g) ∈ parts 7 7 := by
    apply listed _ (seven h)
    intro d hd
    have l := show d ≤ cost (strides (board g)) from
      single_le_sum (f:=fun n => n) (fun _ _ => Nat.zero_le _) hd
    exact mem_Icc.mpr ⟨(belongs.mp hd).1.le,l.trans (seven h)⟩
  have test : ∀ S ∈ parts 7 7, (∀ d ∈ S, d ∣ 7) ∨ (∀ d ∈ S, d ∣ 10) ∨
      (∀ d ∈ S, d ∣ 12) := by decide +kernel
  exact test _ p

theorem single {D : ℕ} :
    (∀ g, Progress g → Compatible (board g) D) ↔ 420 ∣ D := by
  constructor
  · intro u
    have x := u sevenRing witnessed.1
    have y := u twoFive witnessed.2.1
    have z := u threeFour witnessed.2.2
    exact Nat.lcm_dvd (x _ paid7) (Nat.lcm_dvd
      (Nat.lcm_dvd (y _ paid25.1) (y _ paid25.2))
      (Nat.lcm_dvd (z _ paid34.1) (z _ paid34.2)))
  intro e g h d hd
  rcases menu h with a|a|a
  · exact (a _ hd).trans ((by decide : 7 ∣ 420).trans e)
  · exact (a _ hd).trans ((by decide : 10 ∣ 420).trans e)
  exact (a _ hd).trans ((by decide : 12 ∣ 420).trans e)

def Screens (T : Finset ℕ) : Prop :=
  ∀ g, Progress g → ∃ q ∈ T, ∃ b ∈ T, 10 ≤ q ∧ q < b ∧ q.Prime ∧
    ¬b.Prime ∧ Compatible (board g) (b-q)

theorem hits (s : Screens T) (pr : Progress g) (ok : ∀ q ∈ T, RightAtTwo g q) :
    ∃ q ∈ T, q.Prime ∧ Marked g q := by
  obtain ⟨q,u,b,v,_,lt,hp,hc,c⟩ := s g pr
  have d := Nat.add_sub_of_le lt.le
  exact ⟨q,u,hp,marked pr hp c (by rwa [d]) (ok q u) (by rw [d];exact ok _ v)⟩

theorem enough (sub : ({11,13,21,25} : Finset ℕ) ⊆ T) : Screens T := by
  intro g h
  rcases menu h with a|a|a
  · exact ⟨11,sub (by decide),25,sub (by decide),by decide,by decide,
      by decide +kernel,by decide +kernel,fun d hd => (a _ hd).trans (by decide)⟩
  · exact ⟨11,sub (by decide),21,sub (by decide),by decide,by decide,
      by decide +kernel,by decide +kernel,a⟩
  exact ⟨13,sub (by decide),25,sub (by decide),by decide,by decide,
      by decide +kernel,by decide +kernel,a⟩

theorem optimal (limit : ∀ x ∈ T, x ≤ 25) :
    Screens T ↔ ({11,13,21,25} : Finset ℕ) ⊆ T := by
  refine ⟨?_,enough⟩
  intro good
  have forced : ∀ p ∈ Icc 10 25, ∀ q ∈ Icc 10 25,
      p < q → p.Prime → ¬q.Prime →
      (10 ∣ q-p → p=11 ∧ q=21) ∧ (12 ∣ q-p → p=13 ∧ q=25) := by decide +kernel
  obtain ⟨p,u,q,v,h,l,a,b,t⟩ := good twoFive witnessed.2.1
  have r := forced p (mem_Icc.mpr ⟨h,limit _ u⟩) q (mem_Icc.mpr ⟨by omega,limit _ v⟩) l a b
  obtain ⟨rfl,rfl⟩ := r.1 (Nat.lcm_dvd (t _ paid25.1) (t _ paid25.2))
  obtain ⟨p,w,q,y,h,l,a,b,t⟩ := good threeFour witnessed.2.2
  have r := forced p (mem_Icc.mpr ⟨h,limit _ w⟩) q (mem_Icc.mpr ⟨by omega,limit _ y⟩) l a b
  obtain ⟨rfl,rfl⟩ := r.2 (Nat.lcm_dvd (t _ paid34.1) (t _ paid34.2))
  intro m hm
  simp only [mem_insert,mem_singleton] at hm
  rcases hm with rfl|rfl|rfl|rfl <;> assumption

end Goldbach18.Drift59
#print axioms Goldbach18.Drift59.menu
#print axioms Goldbach18.Drift59.single
#print axioms Goldbach18.Drift59.hits
#print axioms Goldbach18.Drift59.optimal
