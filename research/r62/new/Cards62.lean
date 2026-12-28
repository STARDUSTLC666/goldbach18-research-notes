import Check62
/-! First eliminate actions independently, then test only pairs of
surviving actions. Templates with a free R0 leave it unspecified. -/
set_option autoImplicit false
set_option maxRecDepth 4000
set_option maxHeartbeats 4000000
namespace Goldbach18.Change62
open Cross49 Patch60 Masks61

abbrev Duo := Digit × Digit
structure Book where
  left : List (Digit × Cert)
  right : List (Digit × Cert)
  linked : List (Duo × Cert)

def Book.test (B : Book) (s : Start) :=
  (B.left.all fun (a,c) => verify (fill s (some a,none,none)) c) &&
  (B.right.all fun (a,c) => verify (fill s (none,some a,none)) c) &&
  (B.linked.all fun (x,c) => verify (fill s (some x.1,some x.2,none)) c)

def optionsLeft (A : List (Digit × Cert)) :=
  (List.finRange 73).filter fun d => decide (d ∉ A.map Prod.fst)

def Book.possible (B : Book) :=
  ((optionsLeft B.left).product (optionsLeft B.right)).filter
    fun ij => decide (ij ∉ B.linked.map Prod.fst)

variable {w : Word} {s : Start} {z : Fin 18}

theorem fresh {A : List (Digit × Cert)} (x : Digit)
    (h : ∀ c, (x,c) ∈ A → False) : x ∈ optionsLeft A := by
  apply List.mem_filter.mpr
  refine ⟨List.mem_finRange _,?_⟩
  apply decide_eq_true
  intro m
  obtain ⟨⟨a,c⟩,v,rfl⟩ := List.mem_map.mp m
  exact h c v

theorem Book.restrict {B : Book} (good : B.test s=true) (h : w ∈ space (plan s false true))
    (v : Valid (machine w) 14 z) : (w 22,w 24) ∈ B.possible := by
  simp only [Book.test,Bool.and_eq_true,List.all_eq_true] at good
  obtain ⟨⟨a,b⟩,c⟩ := good
  apply List.mem_filter.mpr
  constructor
  · apply List.mem_product.mpr
    constructor
    · apply fresh
      intro d t
      exact sound (extend (x:=(some (w 22),none,none)) h (.inr rfl) (.inl rfl) (.inl rfl))
        d (a (w 22,d) t) v
    · apply fresh
      intro d t
      exact sound (extend (x:=(none,some (w 24),none)) h (.inl rfl) (.inr rfl) (.inl rfl))
        d (b (w 24,d) t) v
  apply decide_eq_true
  intro m
  obtain ⟨⟨⟨i,j⟩,d⟩,u,e⟩ := List.mem_map.mp m
  change (i,j)=(w 22,w 24) at e
  cases e
  exact sound (extend (x:=(some (w 22),some (w 24),none)) h (.inr rfl) (.inr rfl) (.inl rfl))
    d (c ((w 22,w 24),d) u) v

end Goldbach18.Change62
#print axioms Goldbach18.Change62.Book.restrict
