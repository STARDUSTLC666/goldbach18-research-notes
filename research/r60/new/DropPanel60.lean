import DropCount60
/-! Exact choices of inputs when stretching a composite descent into
an illegal descent at a larger prime. The coverage test only concerns
whole-table displacements. -/
set_option autoImplicit false
set_option maxHeartbeats 7000000
set_option maxRecDepth 18000
namespace Goldbach18.Drop60
open Port56 Drift59 Finset
variable {T : Finset ℕ} {m : ℕ}

def Supports (T : Finset ℕ) (d : ℕ) : Prop :=
  ∃ q ∈ T, ∃ b ∈ T, 10 ≤ q ∧ q < b ∧ ¬q.Prime ∧ b.Prime ∧ d ∣ b-q

def Covers (T : Finset ℕ) : Prop :=
  ∀ g, Progress g → ∃ q ∈ T, ∃ b ∈ T, 10 ≤ q ∧ q < b ∧
    ¬q.Prime ∧ b.Prime ∧ Compatible (board g) (b-q)

instance (T : Finset ℕ) (d : ℕ) : Decidable (Supports T d) := by unfold Supports;infer_instance

theorem characterized : Covers T ↔ Supports T 7 ∧ Supports T 10 ∧ Supports T 12 := by
  constructor
  · intro h
    obtain ⟨q,u,b,v,j,l,c,p,e⟩ := h sevenRing witnessed.1
    refine ⟨⟨q,u,b,v,j,l,c,p,e _ paid7⟩,?_⟩
    obtain ⟨q,u,b,v,j,l,c,p,e⟩ := h twoFive witnessed.2.1
    refine ⟨⟨q,u,b,v,j,l,c,p,Nat.lcm_dvd (e _ paid25.1) (e _ paid25.2)⟩,?_⟩
    obtain ⟨q,u,b,v,j,l,c,p,e⟩ := h threeFour witnessed.2.2
    exact ⟨q,u,b,v,j,l,c,p,Nat.lcm_dvd (e _ paid34.1) (e _ paid34.2)⟩
  rintro ⟨h,j,k⟩ g pr
  obtain ⟨d,ok,x⟩ : ∃ d, Compatible (board g) d ∧ Supports T d := by
    rcases menu pr with a|a|a
    · exact ⟨_,a,h⟩
    · exact ⟨_,a,j⟩
    exact ⟨_,a,k⟩
  obtain ⟨q,u,b,v,r,l,c,p,e⟩ := x
  exact ⟨q,u,b,v,r,l,c,p,divides ok e⟩

theorem finds {g : Plug} (t : Covers T) (pr : Progress g)
    (ok : ∀ q ∈ T, RightAtTwo g q) : ∃ q ∈ T, ¬q.Prime ∧ Forced g q := by
  obtain ⟨q,u,b,v,_,lt,hc,hp,c⟩ := t g pr
  have d := Nat.add_sub_of_le lt.le
  exact ⟨q,u,hc,force pr hc c (by rwa [d]) (ok q u) (by rw [d];exact ok _ v)⟩

theorem min37 (scope : T ⊆ Icc 25 37) :
    Covers T ↔ ({25,27,30,37} : Finset ℕ) ⊆ T := by
  constructor
  · intro h
    have valid : ∀ p ∈ Icc 25 37, ∀ q ∈ Icc 25 37,
        p < q → ¬p.Prime → q.Prime →
        (7 ∣ q-p → p=30 ∧ q=37) ∧ (10 ∣ q-p → p=27 ∧ q=37) ∧
        (12 ∣ q-p → p=25 ∧ q=37) := by decide +kernel
    obtain ⟨⟨p,u,q,v,_,l,a,b,d⟩,h10,h12⟩ := characterized.mp h
    obtain ⟨rfl,rfl⟩ := (valid _ (scope u) _ (scope v) l a b).1 d
    obtain ⟨p,w,q,x,_,l,a,b,d⟩ := h10
    obtain ⟨rfl,rfl⟩ := (valid _ (scope w) _ (scope x) l a b).2.1 d
    obtain ⟨p,y,q,z,_,l,a,b,d⟩ := h12
    obtain ⟨rfl,rfl⟩ := (valid _ (scope y) _ (scope z) l a b).2.2 d
    intro n hn
    simp only [mem_insert,mem_singleton] at hn
    rcases hn with rfl|rfl|rfl|rfl <;> assumption
  intro sub
  apply characterized.mpr
  exact ⟨⟨30,sub (by decide),37,sub (by decide),by decide,by decide,by decide +kernel,
    by decide +kernel,by decide⟩,⟨27,sub (by decide),37,sub (by decide),by decide,
    by decide,by decide +kernel,by decide +kernel,by decide⟩,
    ⟨25,sub (by decide),37,sub (by decide),by decide,by decide,by decide +kernel,
      by decide +kernel,by decide⟩⟩

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.characterized
#print axioms Goldbach18.Drop60.finds
#print axioms Goldbach18.Drop60.min37
