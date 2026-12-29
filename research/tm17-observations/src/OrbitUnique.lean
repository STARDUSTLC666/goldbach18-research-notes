import OrbitLabel
import OrbitTrace
/-! Each of the four candidate tables has uniquely determined state names. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
namespace TM17.Next.Orbit
open Touch History
variable {k : ℕ} {M : Machine k}

def Labels (M : Machine k) (f : Fin 17 → Fin k) (x y : Bool) :=
  Function.Bijective f ∧
  ∀ i b, act M (f i) b=(act (variant x y) i b).map (mapped f)

def Shape (M : Machine k) := ∃ f x y, Labels M f x y

theorem nameCheck : ∀ (i j : Fin 17) (u v x y : Bool),
    (∀ b, out (i,b)=out (j,b)) →
    (∀ b c, out (redirect u v (i,b),c)=out (redirect x y (j,b),c)) → i=j := by
  decide +kernel

variable {f g : Fin 17 → Fin k} {u v x y : Bool}

theorem Labels.compare (a : Labels M f u v) (b : Labels M g x y)
    {i j : Fin 17} (e : f i=g j) (c : Bool) :
    out (i,c)=out (j,c) ∧ f (redirect u v (i,c))=g (redirect x y (j,c)) := by
  have r := a.2 i c
  rw [e,b.2 j c,action,action,Option.map_some,Option.map_some] at r
  have same := (Option.some.inj r).symm
  exact ⟨congrArg (fun m => (m.1,m.2.1)) same,congrArg (fun m => m.2.2) same⟩

theorem Labels.unique (a : Labels M f u v) (b : Labels M g x y) :
    f=g ∧ u=x ∧ v=y := by
  have same : f=g := by
    funext i
    obtain ⟨j,e⟩ := b.1.2 (f i)
    have h := a.compare b e.symm
    have ij := nameCheck i j u v x y (fun c => (h c).1)
      (fun c d => (a.compare b (h c).2 d).1)
    subst j
    exact e.symm
  subst g
  refine ⟨rfl,?_⟩
  have agree (i : Fin 17) (c : Bool) :
      redirect u v (i,c)=redirect x y (i,c) :=
    a.1.1 (a.compare b (i:=i) (j:=i) rfl c).2
  have four : ∀ p q r s, redirect p q (16,false)=redirect r s (16,false) →
      redirect p q (12,false)=redirect r s (12,false) → p=r ∧ q=s := by decide +kernel
  exact four u v x y (agree 16 false) (agree 12 false)

theorem Labels.total (a : Labels M f u v) : ∀ z, step M z≠none := by
  rintro ⟨t,w⟩ e
  obtain ⟨i,rfl⟩ := a.1.2 t
  change (act M (f i) (w 0)).map (paint w)=none at e
  rw [a.2,action,Option.map_some,Option.map_some] at e
  contradiction

theorem attained (x y : Bool) : Tracks (variant x y) initial 0 := by
  intro t z ht nz _
  rw [zero_add]
  cases t with
  | zero =>
    have e : initial=z := Option.some.inj ht
    exact ⟨initial.1,by rw [←e];rfl⟩
  | succ t =>
    rw [run_add] at ht
    obtain ⟨a,r,s⟩ := Option.bind_eq_some_iff.mp ht
    have move : step machine a=some z := s
    exact ⟨_,simulate x y r move (remains move nz)⟩

theorem Labels.tracks (a : Labels M f u v) : Tracks M (recode f initial) 0 := by
  intro t z r h pos
  obtain ⟨j,g⟩ := attained u v t z r h pos
  exact ⟨f j,by rw [transfer a.2,g];rfl⟩

theorem Labels.noBlank (a : Labels M f u v) (s : Fin k) (d : ℕ) :
    ¬Tracks M (blank s) d := by
  intro h
  obtain ⟨i,rfl⟩ := a.1.2 s
  obtain ⟨j,r⟩ := h 1 early rfl (by decide +kernel) (by decide)
  change run M (recode f (blank i)) (d+1)=_ at r
  obtain ⟨z,p,c⟩ := quiet u v i (d+1)
  rw [transfer a.2,p,Option.map_some] at r
  have e := congrArg Prod.snd (Option.some.inj r)
  change (view z).2=early.2 at e
  unfold clear at c
  rw [e] at c
  exact (show ¬(early.2 (-26)=false ∨ early.2 1=false) by decide +kernel) c

end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.Labels.unique
#print axioms TM17.Next.Orbit.Labels.noBlank
#print axioms TM17.Next.Orbit.attained
