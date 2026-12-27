import Flood42
/-! Even when a row is allowed to choose an arbitrary program from a
finite list, a subprogression of rows defeats the entire list. -/
set_option autoImplicit false
set_option maxHeartbeats 4100000
namespace New18.Room.Flow42
open Rotor34
open scoped Pointwise
variable {s : Set Grid} {a d : ℕ}

def weight : Grid →+ ℕ where
  toFun x := x 0+x 1
  map_zero' := rfl
  map_add' := by intro x y;simp;omega

lemma wt (x : Grid) : weight x=x 0+x 1 := rfl

def ray (a d : ℕ) : Set ℕ := {k | ∃ n, a+n*d=k}

lemma semi_ray (a d : ℕ) : IsSemilinearSet (ray a d) := by
  have e : ray a d = a +ᵥ (AddSubmonoid.closure ({d} : Set ℕ) : Set ℕ) := by
    ext k
    rw [Set.mem_vadd_set]
    constructor
    · rintro ⟨n,rfl⟩
      exact ⟨n*d,AddSubmonoid.mem_closure_singleton.mpr ⟨n,by simp⟩,rfl⟩
    rintro ⟨b,z,rfl⟩
    obtain ⟨n,rfl⟩ := AddSubmonoid.mem_closure_singleton.mp z
    exact ⟨n,by simp [vadd_eq_add]⟩
  rw [e]
  exact (IsSemilinearSet.closure_of_finite (Set.finite_singleton d)).vadd a

theorem has_ray (l : IsSemilinearSet s) (z : s.Infinite) :
    ∃ x t : Grid, ∃ i : Fin 2, 0<x i ∧ 0<t i ∧ ∀ n : ℕ, x+n • t∈s := by
  obtain ⟨S,f,b,rfl⟩ := l
  by_contra g
  apply z
  apply f.sUnion
  intro u e
  obtain ⟨x,P,_,rfl⟩ := isLinearSet_iff_exists_fg_eq_vadd.mp (b _ e)
  apply (Set.finite_singleton x).subset
  intro y h
  obtain ⟨t,v,rfl⟩ := Set.mem_vadd_set.mp h
  have w : t=0 := by
    funext i
    by_contra a
    have r : 0<t i := Nat.pos_of_ne_zero a
    apply g
    refine ⟨x+t,t,i,by rw [Pi.add_apply];omega,r,?_⟩
    intro n
    apply Set.subset_sUnion_of_mem e
    rw [add_assoc]
    exact Set.mem_vadd_set.mpr ⟨_,P.add_mem v (P.nsmul_mem v n),rfl⟩
  rw [w,vadd_eq_add,add_zero]
  exact Set.mem_singleton _

def fits (s : Set Grid) (k : ℕ) :=
  (∃ x∈s, weight x=k) ∧ ∀ x∈s, weight x=k → ∀ i, Free (2*x i+1)

/-- Every prescribed increasing progression has a subprogression on which
no row admits this particular semilinear set as its true boundary. -/
theorem prune_ray (l : IsSemilinearSet s) (a d : ℕ) (hd : 0<d) :
    ∃ b e : ℕ, 0<e ∧ ray b e ⊆ ray a d ∧ ∀ k∈ray b e, ¬fits s k := by
  have c := l.inter ((semi_ray a d).preimage weight)
  by_cases r : (s ∩ weight ⁻¹' ray a d).Finite
  · obtain ⟨u,v⟩ := (r.image weight).bddAbove
    have sub : ray (a+(u+1)*d) d ⊆ ray a d := by
      rintro _ ⟨n,rfl⟩
      exact ⟨u+1+n,by ring⟩
    refine ⟨_,_,hd,sub,?_⟩
    rintro k m ⟨⟨x,y,z⟩,_⟩
    have w : k≤u := v ⟨x,⟨y,show weight x∈ray a d by rw [z];exact sub m⟩,z⟩
    obtain ⟨n,rfl⟩ := m
    have := Nat.le_mul_of_pos_right (u+1) hd
    omega
  obtain ⟨x,t,i,p,q,m⟩ := has_ray c r
  let n := 2*x i+1
  have u : 0<weight t := by
    rw [wt]
    fin_cases i
    · exact Nat.add_pos_left q _
    exact Nat.add_pos_right _ q
  have j (k : ℕ) : weight (x+((k+1)*n) • t) =
      weight x+n*weight t+k*(n*weight t) := by rw [map_add,map_nsmul,smul_eq_mul];ring
  refine ⟨weight x+n*weight t,n*weight t,Nat.mul_pos (by unfold n;omega) u,?_,?_⟩
  · rintro _ ⟨k,rfl⟩
    rw [←j]
    exact (m _).2
  rintro _ ⟨k,rfl⟩ ⟨_,good⟩
  have z := good _ (m _).1 (j k) i
  rw [Pi.add_apply,Pi.smul_apply,smul_eq_mul,
    show 2*(x i+(k+1)*n*t i)+1=n+n*(2*(k+1)*t i) by unfold n;ring] at z
  exact break_stride _ _ (by unfold n;omega) (by positivity) z

end New18.Room.Flow42
#print axioms New18.Room.Flow42.has_ray
#print axioms New18.Room.Flow42.prune_ray
