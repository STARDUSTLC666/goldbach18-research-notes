import PocketMarks
import PocketCheck

/-! Sharp startup bounds for the fixed R85 table. The negative conclusions
cover every time and every standard even candidate, with no cutoff. -/
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option maxRecDepth 8192
namespace TM17.Next.Pocket
open Cross

theorem classify (x : X) (h : Within x 3) : Enters x ↔ want x.1 (mask x)=true := by
  have v := result (show good (tiny x.1 (mask x)) ((tinyClocks x.1)[(mask x).val]?.getD 0)
      (want x.1 (mask x))=true from tinyDone _ _)
  rw [normalized x h] at v
  exact v

theorem criteria : ∀ s m, want s m=true →
    let y:=view (tiny s m)
    y.2 (-3)=true ∧ y.2 3=true ∧ 4≤weight y ∧ (tinyClocks s)[m.val]?.getD 0≤116 := by
  decide +kernel

theorem tally :
    (List.finRange 17).foldl (fun n s => n+((List.finRange 128).filter (want s)).length) 0=25 := by
  decide +kernel

theorem necessary (x : X) (h : Within x 3) (v : Enters x) :
    x.2 (-3)=true ∧ x.2 3=true ∧ 4≤weight x ∧
    ∃ t≤116, run machine x t=some (view (lane 6 [])) := by
  have w := (classify x h).mp v
  have c := criteria _ _ w
  dsimp only at c
  rw [normalized x h] at c
  refine ⟨c.1,c.2.1,c.2.2.1,_,c.2.2.2,?_⟩
  have g := tinyDone x.1 (mask x)
  unfold smallCheck good at g
  rw [w] at g
  cases e : iterate machine (tiny x.1 (mask x)) ((tinyClocks x.1)[(mask x).val]?.getD 0) with
  | none => rw [e] at g;contradiction
  | some b =>
    rw [e] at g
    have u : b=startSix := of_decide_eq_true g
    have a := iterate_sound e
    rw [normalized x h,u,sixth] at a
    exact a

theorem noneNear (x : X) (h : Within x 2) : ¬Enters x := by
  intro a
  have c := necessary x (fun i u => h i (by omega)) a
  exact absurd ((h 3 (by decide)).symm.trans c.2.1) (by decide)

theorem threeLower (x : X) (h : Within x 3) (w : weight x≤3) : ¬Enters x :=
  fun a => (by have := (necessary x h a).2.2.1;omega)

theorem twoLower (s : Fin 17) (a b : ℤ) (ab : a<b) (h : Enters (dual s a b)) :
    7≤max a.natAbs b.natAbs := by
  by_contra! lo
  let i : Fin 13 := ⟨(a+6).toNat,by omega⟩
  let j : Fin 13 := ⟨(b+6).toNat,by omega⟩
  have lt : i<j := by change (a+6).toNat < (b+6).toNat;omega
  have g := result (show good (twin s i j) ((twinClocks s)[13*i.val+j.val]?.getD 0)
    false=true from twinDone s i j lt)
  rw [twinView, show (i.val-6:ℤ)=a by change ((a+6).toNat:ℤ)-6=a;omega,
      show (j.val-6:ℤ)=b by change ((b+6).toNat:ℤ)-6=b;omega] at g
  exact absurd (g.mp h) (by decide)

theorem attainTwo : Within duo 7 ∧ Enters duo :=
  ⟨fun _ _ => decide_eq_false (by omega),5,3,by decide,by decide,by decide,212,pathTwo⟩

theorem attainThree : Within three 4 ∧ Enters three :=
  ⟨fun _ _ => decide_eq_false (by omega),3,3,by decide,by decide,by decide,47,pathThree⟩

theorem attainFour : Within four 3 ∧ weight four=4 ∧ Enters four :=
  ⟨fourNear,by decide,3,3,by decide,by decide,by decide,42,pathFour⟩

end TM17.Next.Pocket
#print axioms TM17.Next.Pocket.classify
#print axioms TM17.Next.Pocket.tally
#print axioms TM17.Next.Pocket.necessary
#print axioms TM17.Next.Pocket.noneNear
#print axioms TM17.Next.Pocket.threeLower
#print axioms TM17.Next.Pocket.twoLower
#print axioms TM17.Next.Pocket.attainTwo
#print axioms TM17.Next.Pocket.attainThree
#print axioms TM17.Next.Pocket.attainFour
