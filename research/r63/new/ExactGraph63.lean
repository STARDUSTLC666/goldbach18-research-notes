import Count63
/-! Exact finite graph cardinality for duplicate-free vertex lists. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 40000
namespace Goldbach18.Graph63
open Finset Masks61

variable (A : Net) (G K L M : List Digit)

theorem mem_picks {g k l m : Digit} :
    (g,k,l,m) ∈ picks A G K L M ↔
      g ∈ G ∧ k ∈ K ∧ l ∈ L ∧ m ∈ M ∧ Good A g k l m := by
  refine ⟨?_,contains A G K L M⟩
  intro h
  obtain ⟨a,ag,t⟩ := List.mem_flatMap.mp h
  obtain ⟨b,bk,t⟩ := List.mem_flatMap.mp t
  split at t
  next ab =>
    obtain ⟨c,cl,t⟩ := List.mem_flatMap.mp t
    split at t
    next abc =>
      obtain ⟨d,p,e⟩ := List.mem_map.mp t
      obtain ⟨dm,bits⟩ := List.mem_filter.mp p
      simp only [Prod.mk.injEq] at e
      obtain ⟨rfl,rfl,rfl,rfl⟩ := e
      simp only [Nat.testBit_and,Bool.and_eq_true] at abc bits
      exact ⟨ag,bk,cl,dm,ab,abc.1,bits.1.1,abc.2,bits.1.2,bits.2⟩
    contradiction
  contradiction

private lemma indexed {X : List Digit} {f : Digit → List Quad} (tag : Quad → Digit)
    (d : X.Nodup) (fresh : ∀ i, (f i).Nodup)
    (kept : ∀ i w, w ∈ f i → tag w=i) : (X.flatMap f).Nodup :=
  List.nodup_flatMap.mpr ⟨fun i _ => fresh i,d.imp fun {i j} ne w x y =>
    ne ((kept i w x).symm.trans (kept j w y))⟩

private lemma distinctL (g k : Digit) (u v : ℕ) (hl : L.Nodup) (hm : M.Nodup) :
    (picksL A L M g k u v).Nodup := by
  apply indexed (fun w => w.2.2.1) hl
  · intro l
    split
    · exact (hm.filter _).map (fun a b e => by
        change (g,k,l,a)=(g,k,l,b) at e
        simpa using e)
    exact List.nodup_nil
  intro i w h
  split at h
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp h
    rfl
  contradiction

private lemma headL {g k : Digit} {u v : ℕ} {w : Quad}
    (t : w ∈ picksL A L M g k u v) : w.1=g ∧ w.2.1=k := by
  obtain ⟨l,_,b⟩ := List.mem_flatMap.mp t
  split at b
  · obtain ⟨_,_,rfl⟩ := List.mem_map.mp b
    exact ⟨rfl,rfl⟩
  contradiction

private lemma distinctK (g : Digit) (x y z : ℕ)
    (hk : K.Nodup) (hl : L.Nodup) (hm : M.Nodup) :
    (picksK A K L M g x y z).Nodup := by
  apply indexed (fun w => w.2.1) hk
  · intro k
    split
    · exact distinctL _ _ _ _ _ _ _ hl hm
    exact List.nodup_nil
  intro k w t
  split at t
  · exact (headL _ _ _ t).2
  contradiction

theorem distinct (hg : G.Nodup) (hk : K.Nodup) (hl : L.Nodup) (hm : M.Nodup) :
    (picks A G K L M).Nodup := by
  apply indexed Prod.fst hg
  · exact fun _ => distinctK _ _ _ _ _ _ _ _ hk hl hm
  intro g w t
  obtain ⟨k,_,b⟩ := List.mem_flatMap.mp t
  split at b
  · exact (headL _ _ _ b).1
  contradiction

theorem exactCount (hg : G.Nodup) (hk : K.Nodup) (hl : L.Nodup) (hm : M.Nodup) :
    (picks A G K L M).toFinset.card = cost A G K L M := by
  rw [List.toFinset_card_of_nodup (distinct A G K L M hg hk hl hm),length]

end Goldbach18.Graph63
#print axioms Goldbach18.Graph63.mem_picks
#print axioms Goldbach18.Graph63.distinct
#print axioms Goldbach18.Graph63.exactCount
