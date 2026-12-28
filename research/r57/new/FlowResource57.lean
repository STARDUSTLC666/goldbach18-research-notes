import FlowDirection57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {A S : Finset ℕ}

def misses (A : Finset ℕ) (n : ℕ) (f : Tape → Bool) :=
  A.filter fun t => f (word t n) ≠ (visit (t+n)).2

lemma last_bit (t n : ℕ) : word t (n+1)=word t n ++ [(visit (t+n)).2] := by
  rw [word,word,bits_add,visit,full_run,run_add step blank t n];rfl

theorem ambiguity (A : Finset ℕ) (n : ℕ) (f : Tape → Bool) :
    special A n ⊆ catalog (misses A n f) n := by
  intro v h
  obtain ⟨l,r⟩ := mem_inter.mp h
  have m : v++[!(f v)]∈catalog A (n+1) := by
    cases f v
    · exact (mem_filter.mp r).2
    exact (mem_filter.mp l).2
  obtain ⟨t,u,d⟩ := mem_image.mp m
  rw [last_bit] at d
  have e := congrArg List.reverse d
  simp only [List.reverse_append,List.reverse_cons,List.reverse_nil,
    List.cons_append,List.nil_append,List.cons.injEq] at e
  have b : word t n=v := List.reverse_injective e.2
  exact mem_image.mpr ⟨t,mem_filter.mpr ⟨u,by rw [e.1,b];cases f v <;> decide⟩,b⟩

/-- A set of positions intersecting at least one occurrence of each
distinct word. The covering occurrences may start anywhere. -/
def Covers (S A : Finset ℕ) (n : ℕ) := ∀ w∈catalog A n,
  ∃ t, word t n=w ∧ ∃ u∈S, t≤u ∧ u<t+n

theorem covers (h : Covers S A n) : (catalog A n).card ≤ S.card*n := by
  have s : catalog A n ⊆ (S ×ˢ range n).image (fun p => word (p.1-p.2) n) := by
    intro w d
    obtain ⟨t,e,u,p,l,y⟩ := h w d
    exact mem_image.mpr ⟨(u,u-t),mem_product.mpr ⟨p,mem_range.mpr (by omega)⟩,
      by simp only [show u-(u-t)=t by omega];exact e⟩
  exact (card_le_card s).trans (card_image_le.trans_eq (by rw [card_product,card_range]))

theorem costs (z : short T) (c : pos T=k) (e : 6*x ≤ k) :
    (∀ n, 7*x+1 ≤ n → n ≤ 8*x+1 → ∀ f : Tape → Bool,
      x^2 ≤ (misses (mirrored k x) n f).card) ∧
    (∀ S, Covers S (mirrored k x) (8*x+1) → x^2 ≤ 9*S.card) := by
  obtain ⟨_,_,h,g⟩ := at_signal z c e
  constructor
  · intro n l u f
    exact (h n l u).trans ((card_le_card (ambiguity _ _ f)).trans card_image_le)
  intro S p
  by_cases a : x=0
  · simp [a]
  have b := (g.trans (covers p)).trans (Nat.mul_le_mul_left S.card (show 8*x+1≤9*x by omega))
  rw [pow_succ,←Nat.mul_assoc,Nat.mul_comm S.card] at b
  exact Nat.le_of_mul_le_mul_right b (by omega)

end New18.Room.Flow57
#print axioms New18.Room.Flow57.ambiguity
#print axioms New18.Room.Flow57.covers
#print axioms New18.Room.Flow57.costs
