import FlowGrid56
import FlowScale56
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow56
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55
open Finset
variable {i j k t u a b n m r s p q L x : ℕ}

/-- A condition using only observations on a finite prefix. The functions
in the witness are unrestricted. No arithmetical success test occurs here. -/
structure Records (x L T cut : ℕ) (U : Finset ℕ) (R : ℕ→Finset ℕ)
    (E : ℕ→ℕ→ℕ) (B : ℕ→ℕ) (N : ℕ→ℕ→ℕ) : Prop where
  large : x ≤ 4*U.card
  copies : ∀ i∈U, L ≤ (R i).card
  unique_early : ∀ i∈U, ∀ r∈R i, ∀ j∈U, ∀ s∈R j, r≠s ∨ i≠j →
    E r i+x^3<E s j ∨ E s j+x^3<E r i
  unique_late : ∀ i∈U, ∀ j∈U, i<j → B j+x^3<B i
  same : ∀ i∈U, ∀ r∈R i, x^3<N r i ∧ E r i+N r i<cut ∧ cut≤B i ∧ B i+N r i< T ∧
    (∀ a<N r i, visit (E r i+a)=visit (B i+a)) ∧
    visit (E r i+N r i)=(.F,false) ∧ visit (B i+N r i)=(.F,true)
  times : ∀ i∈U, ∀ r∈R i, ∀ s∈R i, r<s →
    N s i=N r i+2*(s-r) ∧ N s i<N r i+4*L ∧ E r i+N r i<E s i

def Compressed (x L T : ℕ) : Prop :=
  ∃ cut U R E B N, Records x L T cut U R E B N

theorem separated (h : Cell r i) (u : Cell s j) (a : x ≤ i) (b : x ≤ j)
    (d : r≠s ∨ i≠j) :
    later r i+x^3<later s j ∨ later s j+x^3<later r i := by
  have := baseline a
  have := baseline b
  rcases lt_trichotomy r s with v|v|v
  · have := h.follows (j:=j) v;omega
  · subst s
    rcases lt_or_gt_of_ne (d.resolve_left (by simp)) with g|g
    · have := ordered h.positive g u.low;omega
    have := ordered u.positive g h.low;omega
  have := u.follows (j:=i) v;omega

theorem R56time (z : short t) (e : pos t=k) (b : Broken k) : t=later k 1 := by
  have v := (short_iff t).mp z
  have f := failed b (show 0 < 1 by decide) (by have := v.2;omega)
  exact Flow54.recover v.1 f.opening.1 (e.trans f.opening.2.symm)

variable {w : ℕ}

theorem measured (c : Scale x L m n) (y : w≤L) (p : 1≤w) (q : 128*w≤m)
    (b : Broken k) (l : 3*x≤k) :
    Records x L (later k 1) (Flow54.start k) (clear x L w) (rows x L) later (later k) length := by
  have g (i : ℕ) (v : i∈clear x L w) := grids c y b l v
  have h (i : ℕ) (v : i∈clear x L w) (r : ℕ) (u : r∈rows x L i) :
      Cell r i := (g i v).panel.all _ u _ le_rfl (by have := c.alive;omega)
  have := c.space
  have := c.alive
  refine ⟨abundant c p q,fun i v => (g i v).panel.many,?_,?_,?_,?_⟩
  · intro i v r u j a s f d
    exact separated (h i v r u) (h j a s f) (g i v).panel.place.1 (g j a).panel.place.1 d
  · intro i v j a d
    have := (g i v).panel.place
    have e := (g j a).panel.place
    have := baseline e.1
    have := ordered (by omega : 0 < i) d (by omega : j≤k)
    omega
  · intro i v r u
    have f := g i v
    have s := f.panel.range _ u
    have d := f.forks r (mem_insert_of_mem u) k (mem_insert_self _ _)
      (by omega) i le_rfl (by omega)
    have a := h _ v _ u
    have j := a.endpoints.2.2
    have m := Flow44.time_le (show r+1≤k by omega)
    have low := Nat.pow_le_pow_left (show x≤ i+1 by have := f.panel.place;omega) 3
    have := d.long
    refine ⟨by omega,j.trans_le m,?_,(f.record l u (by omega) b).2.1,
      fun _ t => (d.same _ t).1,d.old,d.new⟩
    unfold Flow54.start later atRow
    omega
  intro i v r u s f a
  have d := (g i v).spacing l u f a
  unfold stamp at d
  exact ⟨by omega,by omega,d.2.2.2⟩

end New18.Room.Flow56
#print axioms New18.Room.Flow56.separated
#print axioms New18.Room.Flow56.R56time
#print axioms New18.Room.Flow56.measured
