import SplitTape
/-! # First use of the free instruction

A run that reaches a configuration with O0 undefined is also a valid
prefix with any other filling. In particular the success step count
ends at the first visit to O0, and a decrement needs no O0 visit.
-/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Split
variable (o : Hole) {p q t i : ℕ} {x y z : Config 17}

def atO (x : Config 17) : Prop := x.1=14 ∧ x.2 0=false

theorem sameStep (alive : step (table none) x=some y) :
    ¬atO x ∧ step (table o) x=some y := by
  by_cases atOState : x.1=14
  · have bit : x.2 0=true := by
      cases e : x.2 0
      · unfold step at alive
        rw [atOState,e] at alive
        contradiction
      · rfl
    refine ⟨fun h => Bool.false_ne_true (h.2.symm.trans bit),?_⟩
    unfold step at alive ⊢
    rw [atOState,bit] at alive ⊢
    exact alive
  · have eq : table o x.1=table none x.1 := by
      unfold table
      split <;> first | rfl | omega
    refine ⟨fun h => atOState h.1,?_⟩
    unfold step
    rw [eq]
    exact alive

private lemma early (g : run (table none) x t=some y) (le : i≤t) :
    ∃ z, run (table none) x i=some z := by
  rw [← Nat.add_sub_of_le le,run_add] at g
  obtain ⟨w,h,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨w,h⟩

theorem independence (g : run (table none) x t=some y) (le : i≤t) :
    run (table o) x i=run (table none) x i := by
  induction i with
  | zero => rfl
  | succ i ih =>
    obtain ⟨w,path⟩ := early g le
    change (run (table none) x i).bind (step (table none))=some w at path
    obtain ⟨v,prefixPath,last⟩ := Option.bind_eq_some_iff.mp path
    change (run (table o) x i).bind _=(run (table none) x i).bind _
    rw [ih (by omega),prefixPath]
    exact (sameStep o last).2.trans last.symm

theorem avoids (g : run (table none) x t=some y) (lt : i<t)
    (h : run (table o) x i=some z) : ¬atO z := by
  rw [independence o g lt.le] at h
  obtain ⟨w,path⟩ := early g (show i+1≤t by omega)
  change (run (table none) x i).bind (step (table none))=some w at path
  rw [h] at path
  exact (sameStep o (x:=z) (y:=w) path).1

theorem firstSignal (hp : p.Prime) (hq : q.Prime) :
    run (table o) (pair' p q) (successTime p q)=some (signal p q) ∧
    atO (signal p q) ∧
    ∀ j, j<successTime p q → ∀ c, run (table o) (pair' p q) j=some c → ¬atO c :=
  ⟨doublePrime o hp hq,⟨rfl,signalRead p q⟩,
    fun _ lt _ h => avoids o (doublePrime none hp hq) lt h⟩

def dropTime (p q : ℕ) := if p.Prime then rightTime p q else leftTime p

theorem noSignal (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) :
    run (table o) (pair' p q) (dropTime p q)=some (pair' (p-1) (q+1)) ∧
    ∀ j, j≤dropTime p q → ∀ c, run (table o) (pair' p q) j=some c → ¬atO c := by
  have g : run (table none) (pair' p q) (dropTime p q)=some (pair' (p-1) (q+1)) := by
    unfold dropTime
    split
    · exact rightComposite none (by assumption) hq (fun h => bad ⟨by assumption,h⟩)
    · exact leftComposite none hp (by assumption) q
  refine ⟨(independence o g le_rfl).trans g,?_⟩
  intro j hj c h
  rcases hj.eq_or_lt with e|lt
  · rw [e,independence o g le_rfl,g] at h
    rw [←Option.some.inj h]
    exact fun atSlot => (by decide : (1:Fin 17)≠14) atSlot.1
  · exact avoids o g lt h

end TM17.Split
#print axioms TM17.Split.independence
#print axioms TM17.Split.firstSignal
#print axioms TM17.Split.noSignal
