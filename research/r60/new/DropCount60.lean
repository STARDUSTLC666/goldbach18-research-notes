import DropUnit60
/-! Count erased positions in disjoint windows, including the first
cell of the second block. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace Goldbach18.Drop60
open Seed55 Cross49 Strip58 Port56 Drift59 Finset
variable {k c n p q a b D : ℕ} {M : Machine k} {o z : Fin k} {f : ℕ → A k} {g : Plug}

theorem count (_w : Trace M o p q a b n f)
    (win : ∀ l : ℤ, (p:ℤ)+2 ≤ l → l+c ≤ (p:ℤ)+q+2 → Cut f n l (l+c)) :
    (q+1)/(c+1) ≤ (erased f p q n).card := by
  let m := (q+1)/(c+1)
  let base (i : Fin m) : ℤ := (p:ℤ)+2+↑(i.val*(c+1))
  have endAt (i : Fin m) : base i+c ≤ (p:ℤ)+q+2 := by
    have u : (i.val+1)*(c+1) ≤ q+1 :=
      (Nat.mul_le_mul_right _ i.isLt).trans (Nat.div_mul_le_self _ _)
    rw [Nat.succ_mul] at u
    unfold base
    omega
  have point (i : Fin m) : ∃ t, t < n ∧ base i ≤ (f t).p ∧
      (f t).p ≤ base i+c ∧ erase f t :=
    win (base i) (by unfold base;omega) (endAt i)
  choose t ht using point
  let g (i : Fin m) := (f (t i)).p
  have strict : StrictMono g := by
    intro i j ij
    have u : (i.val+1)*(c+1) ≤ j.val*(c+1) := Nat.mul_le_mul_right _ ij
    rw [Nat.succ_mul] at u
    have v := (ht i).2.2.1
    have r := (ht j).2.1
    unfold g
    unfold base at v r
    omega
  have sub : univ.image g ⊆ erased f p q n := by
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    obtain ⟨v,s,h,e⟩ := ht i
    have z := endAt i
    exact mem_image.mpr ⟨t i,mem_filter.mpr ⟨mem_range.mpr v,
      by unfold base at s;omega,h.trans z,e⟩,rfl⟩
  have bound := card_le_card sub
  rwa [card_image_of_injective _ strict.injective,card_univ,Fintype.card_fin] at bound

theorem Mark.count (h : Mark M o q c) (tr : Trace M o 2 q 1 (q+1) n f) :
    (q+1)/(c+1) ≤ (erased f 2 q n).card :=
  Drop60.count tr (fun l a b => h n f tr l (by omega) (by omega))

def Forced (g : Plug) (q : ℕ) := drops g 2 q ∧ Mark (board g) 14 q 10

theorem Forced.writes (h : Forced g q) :
    Writes (board g) 14 2 q 1 (q+1) ((q+1)/11) :=
  ⟨h.1,fun _ _ tr => Mark.count h.2 tr⟩

theorem force (pr : Progress g) (a : ¬q.Prime)
    (ok : Compatible (board g) D) (hp : (q+D).Prime)
    (early : RightAtTwo g q) (later : RightAtTwo g (q+D)) : Forced g q :=
  ⟨early.2 a,test pr ok hp later⟩

lemma divides {A B : ℕ} (ok : Compatible M A) (d : A ∣ B) : Compatible M B :=
  fun _ u => (ok _ u).trans d

theorem firstFour (pr : Progress g)
    (ok : ∀ q ∈ ({25,27,30,37} : Finset ℕ), RightAtTwo g q) :
    Forced g 25 ∨ Forced g 27 ∨ Forced g 30 := by
  rcases menu pr with seven|ten|twelve
  · exact .inr (.inr (force (q:=30) pr (by decide +kernel) seven (by decide +kernel)
      (ok 30 (by decide)) (ok 37 (by decide))))
  · exact .inr (.inl (force (q:=27) pr (by decide +kernel) ten (by decide +kernel)
      (ok 27 (by decide)) (ok 37 (by decide))))
  exact .inl (force (q:=25) pr (by decide +kernel) twelve (by decide +kernel)
    (ok 25 (by decide)) (ok 37 (by decide)))

theorem three (pr : Progress g)
    (ok : ∀ q ∈ ({25,27,97} : Finset ℕ), RightAtTwo g q) :
    Forced g 25 ∨ Forced g 27 := by
  have a (t : Compatible (board g) 70) : Forced g 27 :=
    force (q:=27) pr (by decide +kernel) t (by decide +kernel)
      (ok 27 (by decide)) (ok 97 (by decide))
  rcases menu pr with seven|ten|twelve
  · exact .inr (a (divides seven (by decide)))
  · exact .inr (a (divides ten (by decide)))
  exact .inl (force (q:=25) (D:=72) pr (by decide +kernel)
    (divides twelve (by decide)) (by decide +kernel)
    (ok 25 (by decide)) (ok 97 (by decide)))

end Goldbach18.Drop60
#print axioms Goldbach18.Drop60.count
#print axioms Goldbach18.Drop60.Forced.writes
#print axioms Goldbach18.Drop60.firstFour
#print axioms Goldbach18.Drop60.three
