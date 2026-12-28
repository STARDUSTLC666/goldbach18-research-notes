import GapJCycle
import Mathlib.Data.Set.Card
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller has J0 set to 1LD and starts in J. It performs unbounded
trial computations but does not implement the desired Goldbach search.
-/
/-! The exact number of marked cells and the leftmost one at each return.
Positions are relative to the head, in the same coordinates as TM17.run. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Gap.J

private def locations (f : ℕ → ℤ) : Bits → Finset ℤ
  | [] => ∅
  | b::l => if b then insert (f 0) (locations (fun i => f (i+1)) l)
      else locations (fun i => f (i+1)) l

private theorem belongs (f : ℕ → ℤ) (l : Bits) (z : ℤ) :
    z ∈ locations f l ↔ ∃ i : ℕ, z=f i ∧ l[i]?.getD false=true := by
  induction l generalizing f with
  | nil => simp [locations]
  | cons b l ih =>
    constructor
    · intro h
      have back (g : z ∈ locations (fun i => f (i+1)) l) :
          ∃ i : ℕ, z=f i ∧ (b::l)[i]?.getD false=true := by
        obtain ⟨i,e,t⟩ := (ih _).mp g
        exact ⟨i+1,e,t⟩
      cases b with
      | false => exact back h
      | true =>
        rcases Finset.mem_insert.mp h with e|g
        · exact ⟨0,e,rfl⟩
        · exact back g
    · rintro ⟨i,e,t⟩
      cases i with
      | zero =>
        change b=true at t
        subst b
        exact Finset.mem_insert.mpr (.inl e)
      | succ i =>
        have g := (ih (fun n => f (n+1))).mpr ⟨i,e,t⟩
        cases b with
        | false => exact g
        | true => exact Finset.mem_insert.mpr (.inr g)

private theorem cardLocations (f : ℕ → ℤ) (inj : Function.Injective f) (l : Bits) :
    (locations f l).card=l.count true := by
  induction l generalizing f with
  | nil => rfl
  | cons b l ih =>
    have ne : f 0 ∉ locations (fun n => f (n+1)) l := by
      intro h
      obtain ⟨j,e,_⟩ := (belongs _ _ _).mp h
      have := inj e
      omega
    have h := ih (fun n => f (n+1)) (fun _ _ e => Nat.succ.inj (inj e))
    cases b with
    | false => simpa [locations,List.count_cons] using h
    | true =>
      rw [locations,ite_eq_left rfl,Finset.card_insert_of_notMem ne,h,List.count_cons]
      rfl

theorem markedView (x : Tape 17) :
    {z : ℤ | (view x).2 z=true}.ncard=x.left.count true+(x.here::x.right).count true := by
  let a := locations Int.negSucc x.left
  let b := locations Int.ofNat (x.here::x.right)
  have parts : Disjoint a b := by
    apply Finset.disjoint_left.mpr
    intro z h g
    obtain ⟨_,rfl,_⟩ := (belongs _ _ _).mp h
    obtain ⟨_,e,_⟩ := (belongs _ _ _).mp g
    contradiction
  have all : {z : ℤ | (view x).2 z=true}=↑(a∪b) := by
    ext z
    simp only [Set.mem_ofPred_eq,Finset.mem_coe,Finset.mem_union]
    constructor
    · intro h
      cases z with
      | negSucc i => exact .inl ((belongs _ _ _).mpr ⟨i,rfl,h⟩)
      | ofNat i =>
        apply Or.inr
        apply (belongs _ _ _).mpr
        exact ⟨i,rfl,by cases i <;> exact h⟩
    · rintro (h|h)
      · obtain ⟨_,rfl,g⟩ := (belongs _ _ _).mp h
        exact g
      · obtain ⟨i,rfl,g⟩ := (belongs _ _ _).mp h
        cases i <;> exact g
  rw [all,Set.ncard_coe_finset,Finset.card_union_of_disjoint parts]
  exact congrArg₂ Nat.add (cardLocations _ (fun _ _ h => Int.negSucc.inj h) _)
    (cardLocations _ (fun _ _ h => Int.ofNat.inj h) _)

private theorem lengthOnes (k : ℕ) (l : Bits) : (one k l).length=l.length+k := by
  induction k with
  | zero => rfl
  | succ k ih => exact congrArg Nat.succ ih

private theorem countOnes (k : ℕ) (l : Bits) : (one k l).count true=l.count true+k := by
  induction k with
  | zero => rfl
  | succ k ih =>
    change (true::one k l).count true=_
    rw [List.count_cons,ih]
    rfl

theorem pileSize (n : ℕ) : (pile n).length=58*n ∧ (pile n).count true=56*n := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    simp only [pile,stack,lengthOnes,countOnes,List.length_cons,List.count_cons,ih.1,ih.2]
    simp
    omega

theorem marks (n : ℕ) : {z : ℤ | (entry 5 2 (pile n)).2 z=true}.ncard=4+56*n := by
  unfold entry
  rw [markedView]
  change ([false,false,false,false,true,true,false]++pile n).count true+
    [false,true,true,false].count true=_
  simp [(pileSize n).2]
  omega

theorem boundary (n : ℕ) : (pile (n+1))[58*n+56]?.getD false=true ∧
    (pile (n+1))[58*n+57]?.getD false=false := by
  induction n with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    rw [show 58*(n+1)+56=58*n+56+58 by omega,show 58*(n+1)+57=58*n+57+58 by omega,
      skipBlock,skipBlock]
    exact ih

def leftEdge (n : ℕ) : ℤ := -6-58*(n:ℤ)

theorem leftmost (n : ℕ) : (entry 5 2 (pile n)).2 (leftEdge n)=true ∧
    ∀ z : ℤ, z<leftEdge n → (entry 5 2 (pile n)).2 z=false := by
  constructor
  · cases n with
    | zero => rfl
    | succ n =>
      rw [show leftEdge (n+1)=Int.negSucc (58*n+56+7) by unfold leftEdge;omega]
      exact (boundary n).1
  · intro z lt
    unfold leftEdge at lt
    cases z with
    | ofNat j =>
      rw [show Int.ofNat j=(j:ℤ) from rfl] at lt
      omega
    | negSucc j =>
      have far : 58*n+6≤j := by omega
      by_cases e : j=58*n+6
      · subst j
        cases n with
        | zero => rfl
        | succ n =>
          rw [show 58*(n+1)+6=58*n+57+7 by omega]
          exact (boundary n).2
      · let l := [false,false,false,false,true,true,false]++pile n
        change l[j]?.getD false=false
        have len : l.length=7+58*n := by simp [l,(pileSize n).1];omega
        rw [List.getElem?_eq_none (by omega : l.length≤j)]
        rfl

theorem measured (n : ℕ) : ∃ y, run machine (blank 9) (clock n)=some y ∧
    {z : ℤ | y.2 z=true}.ncard=4+56*n ∧ y.2 (leftEdge n)=true ∧
    (∀ z : ℤ, z<leftEdge n → y.2 z=false) :=
  ⟨_,path n,marks n,leftmost n⟩

end TM17.Gap.J
#print axioms TM17.Gap.J.markedView
#print axioms TM17.Gap.J.pileSize
#print axioms TM17.Gap.J.marks
#print axioms TM17.Gap.J.leftmost
#print axioms TM17.Gap.J.measured
