import OrbitClass
/-! A stronger obstruction for the finite action words. Even allowing
a fresh start on blank at an arbitrary state for each observation,
one of the required actions is never available. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Next.Orbit
open Touch History

theorem firstBits : ∀ x y s (n : Fin 5), (tapeAt x y s n.val).here=true →
    (tapeAt x y s n.val).s=8 := by decide +kernel

theorem safeRead {y : Bool} {a : Tape 17} (h : steady y a) : a.here=false := by
  rcases h with ⟨e,_⟩|⟨e,_⟩|⟨_,rfl|rfl⟩
  · exact e
  · exact e
  · rfl
  rfl

theorem blankRead (x y : Bool) (s : Fin 17) (t : ℕ) :
    ∃ z, run (variant x y) (blank s) t=some z ∧ (z.2 0=true → z.1=8) := by
  rw [←view_vacant]
  by_cases e : t<5
  · obtain ⟨g,_⟩ := History.first x y s ⟨t,e⟩
    exact ⟨_,iterate_sound g,firstBits x y s ⟨t,e⟩⟩
  have tail (i : ℕ) : ∃ a, Go (variant x y) (4+i) (vacant s) a ∧ steady y a := by
    induction i with
    | zero =>
      obtain ⟨g,_,h⟩ := History.first x y s 4
      exact ⟨_,g,h rfl⟩
    | succ i ih =>
      obtain ⟨a,g,h⟩ := ih
      obtain ⟨b,v,p⟩ := persists x h
      exact ⟨_,g.plus v,p⟩
  rw [show t=4+(t-4) by omega]
  obtain ⟨a,g,h⟩ := tail (t-4)
  refine ⟨_,iterate_sound g,?_⟩
  intro c
  exact (Bool.false_ne_true ((safeRead h).symm.trans c)).elim

variable {k : ℕ} {M : Machine k}

theorem rightOnOne (h : Records M) (le : k≤17) (s : Fin k) (t : ℕ)
    {z : Config k} (r : run M (blank s) t=some z) (c : z.2 0=true) :
    ∃ j, act M z.1 true=some (true,true,j) := by
  obtain ⟨_,f,x,y,b,e⟩ := classify h le
  obtain ⟨i,rfl⟩ := b.2 s
  obtain ⟨a,g,v⟩ := blankRead x y i t
  change run M (recode f (blank i)) t=some z at r
  rw [transfer e,g,Option.map_some] at r
  have eq := Option.some.inj r
  subst z
  change ∃ j, act M (f a.1) true=some (true,true,j)
  exact ⟨f 11,by rw [v c,e];rfl⟩

def SeparateStarts (M : Machine k) :=
  ∃ q, Atlas M q chart ∧ ∀ i, chart i < 8 → ∃ s t w,
    run M (blank s) t=some (q i,w) ∧ w 0=input (chart i)

theorem noSeparateStarts (le : k≤17) : ¬SeparateStarts M := by
  rintro ⟨q,h,e⟩
  obtain ⟨s,t,w,r,v⟩ := e 1 (by decide +kernel)
  obtain ⟨j,g⟩ := rightOnOne ⟨q,h⟩ le s t r v
  change act M (q 1) true=some (true,true,j) at g
  have a : act M (q 1) true=some (true,false,q 2) := h.read 1 (by decide +kernel)
  rw [a] at g
  exact Bool.false_ne_true (congrArg (fun e : Move k => e.2.1) (Option.some.inj g))
end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.blankRead
#print axioms TM17.Next.Orbit.rightOnOne
#print axioms TM17.Next.Orbit.noSeparateStarts
