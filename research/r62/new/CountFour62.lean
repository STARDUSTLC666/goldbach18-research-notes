import FourDefs62
/-! Project to the four independently restricted slots and the R0 slot.
Repetitions in an allow-list only weaken the upper bound. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 16000
namespace Goldbach18.Four62
open Finset Patch60 Masks61 Change62

def key (w : Word) := (w 34,(((w 12,w 20),w 22),w 24))

def box (s : Start) (B : Allow) :=
  options (plan s true true) 34 ×ˢ
    (((B.g.toFinset ×ˢ B.k.toFinset) ×ˢ B.l.toFinset) ×ˢ B.m.toFinset)

def weight (s : Start) := if s=.one then 1 else 73

lemma weight_eq (s : Start) : (options (plan s true true) 34).card=weight s := by
  cases s <;> simp [options,plan,Digit,weight]

lemma boxSize (s : Start) (B : Allow) : (box s B).card ≤ weight s * vol B := by
  simp only [box,card_product,weight_eq,vol]
  exact Nat.mul_le_mul_left _ (Nat.mul_le_mul
    (Nat.mul_le_mul (Nat.mul_le_mul (List.toFinset_card_le _) (List.toFinset_card_le _))
      (List.toFinset_card_le _)) (List.toFinset_card_le _))

lemma inject {s : Start} {w v : Word}
    (a : w ∈ space (plan s true true)) (b : v ∈ space (plan s true true))
    (h : key w=key v) : w=v := by
  simp only [key,Prod.mk.injEq] at h
  obtain ⟨e,⟨⟨g,k⟩,l⟩,m⟩ := h
  funext i
  by_cases q : i=34
  · exact q.symm ▸ e
  by_cases p : i=12
  · exact p.symm ▸ g
  by_cases j : i=20
  · exact j.symm ▸ k
  by_cases y : i=22
  · exact y.symm ▸ l
  by_cases x : i=24
  · exact x.symm ▸ m
  have q' : i.val≠34 := fun e => q (Fin.ext e)
  have p' : i.val≠12 := fun e => p (Fin.ext e)
  have j' : i.val≠20 := fun e => j (Fin.ext e)
  have y' : i.val≠22 := fun e => y (Fin.ext e)
  have x' : i.val≠24 := fun e => x (Fin.ext e)
  have u : plan s true true i=some (digit (template s) i) := by
    unfold plan
    rw [ite_eq_right (by omega)]
  exact (forced a _ u).trans (forced b _ u).symm

theorem per (T : Finset Word) (s : Start) (B : Allow)
    (h : ∀ w ∈ T, w ∈ space (plan s true true) → Pass B w) :
    (T ∩ space (plan s true true)).card ≤ weight s * vol B := by
  have sub : (T ∩ space (plan s true true)).image key ⊆ box s B := by
    intro v hv
    obtain ⟨w,hw,rfl⟩ := mem_image.mp hv
    obtain ⟨u,d⟩ := mem_inter.mp hw
    obtain ⟨g,k,l,m⟩ := h w u d
    simp only [box,key,mem_product,List.mem_toFinset]
    exact ⟨Fintype.mem_piFinset.mp d 34,⟨⟨g,k⟩,l⟩,m⟩
  have e := (card_le_card sub).trans (boxSize s B)
  rw [card_image_of_injOn] at e
  · exact e
  intro w hw v hv g
  exact inject (s:=s) (mem_inter.mp hw).2 (mem_inter.mp hv).2 g

theorem bound (T : Finset Word) (a b c : Allow) (sub : T ⊆ «universe»)
    (ha : ∀ w ∈ T, w ∈ space (plan .one true true) → Pass a w)
    (hb : ∀ w ∈ T, w ∈ space (plan .fast true true) → Pass b w)
    (hc : ∀ w ∈ T, w ∈ space (plan .mid true true) → Pass c w) :
    T.card ≤ vol a + 73*vol b + 73*vol c := by
  have d (s t : Start) (n : s ≠ t) :
      Disjoint (T ∩ space (plan s true true)) (T ∩ space (plan t true true)) :=
    (apart n).mono inter_subset_right inter_subset_right
  have f := per T .one a ha
  have g := per T .fast b hb
  have i := per T .mid c hc
  rw [show weight .one=1 by rfl,one_mul] at f
  conv_lhs => rw [←inter_eq_left.mpr sub]
  rw [«universe»,inter_union_distrib_left,inter_union_distrib_left,
    card_union_of_disjoint (disjoint_union_left.mpr
      ⟨d .one .mid (by decide),d .fast .mid (by decide)⟩),
    card_union_of_disjoint (d .one .fast (by decide))]
  exact Nat.add_le_add (Nat.add_le_add f g) i

end Goldbach18.Four62
#print axioms Goldbach18.Four62.boxSize
#print axioms Goldbach18.Four62.inject
#print axioms Goldbach18.Four62.per
#print axioms Goldbach18.Four62.bound
