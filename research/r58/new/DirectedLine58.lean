import BootNarrow58
/-! Only transitions preserving a one and moving in the required
direction enter the pigeonhole count. Self-loops can be pumped at once.
No hypothesis on the number or direction of intermediate reversals. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace Goldbach18.Strip58
open Seed55 Twin33 Cross48
variable {k : ℕ} {M : Machine k} {l h i j u : ℤ} {a b : Fin k}

def Room (M : Machine k) (c : ℕ) :=
  ∀ d : Bool, ∃ S : Finset (Fin k), S.card ≤ c ∧
    ∀ s t : Fin k, act M s true = some (true,d,t) → s ≠ t → s ∈ S

namespace Line
lemma crossing (p : Line M l h a i b j) (d : Bool)
    (span : d=true ∧ i ≤ u ∧ u < j ∨ d=false ∧ j < u ∧ u ≤ i) :
    ∃ z t, Line M l h a i z u ∧ l ≤ u ∧ u ≤ h ∧
      act M z true = some (true,d,t) ∧ Line M l h t (u+dir d) b j := by
  induction p with
  | refl => omega
  | @next a b c i j k m x y z g p ih =>
    by_cases r : i=u ∧ m=d
    · obtain ⟨rfl,rfl⟩ := r
      subst j
      exact ⟨_,_,.refl _ _,x,y,z,p⟩
    have subs : d=true ∧ j ≤ u ∧ u < k ∨ d=false ∧ k < u ∧ u ≤ j := by
      cases d <;> cases m <;> simp [dir] at g span r ⊢ <;> omega
    obtain ⟨s,t,f,rest⟩ := ih subs
    exact ⟨s,t,.next x y z g f,rest⟩

/-- A subpath whose net displacement is bounded solely by the
number of available non-self departures in the travel direction. -/
theorem shortLoop {c : ℕ} (room : Room M c) (p : Line M l h a i b j)
    (d : Bool) (wide : d=true ∧ i+↑c+1 ≤ j ∨ d=false ∧ j+↑c+1 ≤ i) :
    ∃ z u v, Line M l h a i z u ∧ Line M l h z u z v ∧ Line M l h z v b j ∧
      (d=true ∧ u < v ∧ v ≤ u+↑(max c 1) ∨ d=false ∧ v < u ∧ u ≤ v+↑(max c 1)) := by
  let slot (r : ℕ) := if d then i+r else i-r
  have zero : slot 0=i := by simp [slot]
  obtain ⟨f,z,g,w⟩ := p.sample slot zero (c+1) (by
    intro r hr
    cases d <;> simp [slot] at wide ⊢ <;> omega)
  have each (r : Fin (c+1)) := (g r (r.val+1) (by omega) (by omega)).crossing
    (u:=slot r) d (by cases d <;> simp [slot])
  choose s t pre lo hi act1 post using each
  have init (r : Fin (c+1)) : Line M l h a i (s r) (slot r) := by
    have v := (g 0 r (by omega) (by omega)).join (pre r)
    rwa [z,zero] at v
  have fin (r : Fin (c+1)) := (g (r.val+1) (c+1) (by omega) le_rfl).join w
  by_cases self : ∃ r, s r=t r
  · obtain ⟨r,e⟩ := self
    have step := act1 r
    have out := (post r).join (fin r)
    rw [←e] at step out
    exact ⟨s r,_,_,init r,.next (lo r) (hi r) step rfl (.refl _ _),out,
      by cases d <;> simp [dir]; omega⟩
  obtain ⟨S,le,mem⟩ := room d
  let tag (r : Fin (c+1)) : ↥S := ⟨s r,mem _ _ (act1 r) (fun e => self ⟨r,e⟩)⟩
  obtain ⟨r,v,n,x⟩ := Fintype.exists_ne_map_eq_of_card_lt tag (by simp;omega)
  have eq : s r=s v := congrArg Subtype.val x
  obtain ⟨r,v,lt,eq⟩ : ∃ r v : Fin (c+1), r < v ∧ s r=s v := by
    rcases lt_or_gt_of_ne n with u|u
    · exact ⟨r,v,u,eq⟩
    exact ⟨v,r,u,eq.symm⟩
  have pair (m : Fin (c+1)) : Line M l h (s m) (slot m) (f (m.val+1)) (slot (m.val+1)) :=
    .next (lo m) (hi m) (act1 m) rfl (post m)
  have mid := ((pair r).join (g (r.val+1) v lt (by omega))).join (pre v)
  have start := init r
  rw [eq] at mid start
  refine ⟨_,_,_,start,mid,(pair v).join (fin v),?_⟩
  cases d <;> simp [slot] <;> omega
end Line
end Goldbach18.Strip58
#print axioms Goldbach18.Strip58.Line.shortLoop
