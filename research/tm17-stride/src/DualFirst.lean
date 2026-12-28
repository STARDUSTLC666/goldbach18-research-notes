import DualTape
/-! # First use of the free instruction

A run that reaches a configuration with J0 undefined is also a valid
prefix with any other filling. In particular the success step count
ends at the first visit to J0, and a decrement needs no J0 visit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Dual
variable (o : Hole) {p q t i : ℕ} {x y z : Config 17}

def atSlot (x : Config 17) : Prop := (x.1=9 ∨ x.1=16) ∧ x.2 0=false

theorem sameStep (alive : step (table idle) x=some y) :
    ¬atSlot x ∧ step (table o) x=some y := by
  by_cases state : x.1=9 ∨ x.1=16
  · have bit : x.2 0=true := by
      cases e : x.2 0
      · unfold step at alive
        rcases state with a|a <;> rw [a,e] at alive <;> contradiction
      · rfl
    refine ⟨fun h => Bool.false_ne_true (h.2.symm.trans bit),?_⟩
    unfold step at alive ⊢
    rcases state with a|a <;> rw [a,bit] at alive ⊢ <;> exact alive
  · have eq : table o x.1=table idle x.1 := by
      have n9 : x.1≠9 := fun h => state (.inl h)
      have n16 : x.1≠16 := fun h => state (.inr h)
      have cases0 : x.1=0 ∨ x.1=1 ∨ x.1=2 ∨ x.1=3 ∨ x.1=4 ∨ x.1=5 ∨ x.1=6 ∨ x.1=7 ∨ x.1=8 ∨ x.1=10 ∨ x.1=11 ∨ x.1=12 ∨ x.1=13 ∨ x.1=14 ∨ x.1=15 := by omega
      rcases cases0 with e|e|e|e|e|e|e|e|e|e|e|e|e|e|e <;> rw [e] <;> rfl
    refine ⟨fun h => state h.1,?_⟩
    unfold step
    rw [eq]
    exact alive

private lemma early (g : run (table idle) x t=some y) (le : i≤t) :
    ∃ z, run (table idle) x i=some z := by
  rw [← Nat.add_sub_of_le le,run_add] at g
  obtain ⟨w,h,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨w,h⟩

theorem independence (g : run (table idle) x t=some y) (le : i≤t) :
    run (table o) x i=run (table idle) x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨w,path⟩ := early g le
    change (run (table idle) x i).bind (step (table idle))=some w at path
    obtain ⟨v,prefixPath,last⟩ := Option.bind_eq_some_iff.mp path
    change (run (table o) x i).bind _=(run (table idle) x i).bind _
    rw [ih (by omega),prefixPath]
    exact (sameStep o last).2.trans last.symm

theorem avoids (g : run (table idle) x t=some y) (lt : i<t)
    (h : run (table o) x i=some z) : ¬atSlot z := by
  rw [independence o g lt.le] at h
  obtain ⟨w,path⟩ := early g (show i+1≤t by omega)
  change (run (table idle) x i).bind (step (table idle))=some w at path
  rw [h] at path
  exact (sameStep o (x:=z) (y:=w) path).1

theorem firstSignal (hp : p.Prime) (hq : q.Prime) :
    run (table o) (pair' p q) (successTime p q)=some (signal p q) ∧
    atSlot (signal p q) ∧
    ∀ j, j<successTime p q → ∀ c, run (table o) (pair' p q) j=some c → ¬atSlot c :=
  ⟨doublePrime o hp hq,⟨Or.inl rfl,signalRead p q⟩,
    fun _ lt _ h => avoids o (doublePrime idle hp hq) lt h⟩

def dropTime (p q : ℕ) := if p.Prime then rightTime p q else leftTime p

theorem noSignal (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    run (table o) (pair' p q) (dropTime p q)=some (pair' (p-1) (q+1)) ∧
    ∀ j, j≤dropTime p q → ∀ c, run (table o) (pair' p q) j=some c → ¬atSlot c := by
  have g : run (table idle) (pair' p q) (dropTime p q)=some (pair' (p-1) (q+1)) := by
    unfold dropTime
    split
    · exact rightComposite idle (by assumption) hq (fun h => bad ⟨by assumption,h⟩)
    · exact leftComposite idle hp (by assumption) q
  refine ⟨(independence o g le_rfl).trans g,?_⟩
  intro j hj c h
  rcases hj.eq_or_lt with e|lt
  · rw [e,independence o g le_rfl,g] at h
    rw [←Option.some.inj h]
    exact fun atSlot => (by decide : ¬((1:Fin 17)=9 ∨ (1:Fin 17)=16)) atSlot.1
  · exact avoids o g lt h

end TM17.Dual
#print axioms TM17.Dual.independence
#print axioms TM17.Dual.firstSignal
#print axioms TM17.Dual.noSignal
