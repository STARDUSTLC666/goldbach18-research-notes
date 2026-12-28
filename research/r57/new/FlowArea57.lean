import FlowChoice57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {A : Finset ℕ}

lemma disjoint_home (a : Home k t n) (b : Home k u n) (l : t<u) : t+n<u := by
  by_contra! h
  have e := b.1 (t+n-u) (by omega)
  rw [Nat.add_sub_of_le h,a.2.1] at e
  omega

def labor (k a b : ℕ) := (Ico a b).filter fun t => (k:ℤ) ≤ pos t

theorem occupied (e : ∀ t∈A, a ≤ t ∧ t+n < b ∧ Home k t n) :
    A.card*n ≤ (labor k a b).card := by
  rw [← card_range n, ← card_product]
  apply card_le_card_of_injOn (fun p => p.1+p.2)
  · rintro ⟨t,i⟩ h
    obtain ⟨v,l⟩ := mem_product.mp h
    obtain ⟨y,z,d⟩ := e t v
    have := mem_range.mp l
    change t+i ∈ labor k a b
    exact mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,by omega⟩,d.1 i this⟩
  rintro ⟨t,i⟩ h ⟨u,j⟩ d f
  change t+i=u+j at f
  obtain ⟨v,l⟩ := mem_product.mp h
  obtain ⟨w,r⟩ := mem_product.mp d
  have := mem_range.mp l
  have := mem_range.mp r
  rcases lt_trichotomy t u with y|y|y
  · have := disjoint_home (e t v).2.2 (e u w).2.2 y;omega
  · exact Prod.ext y (show i=j by omega)
  have := disjoint_home (e u w).2.2 (e t v).2.2 y;omega

theorem two_areas (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    x^2*n ≤ (labor k 0 (Flow54.start k)).card ∧
    x^2*n ≤ (labor k (Flow54.start k) T).card := by
  classical
  obtain ⟨p,q,_⟩ := same_square z c e l h
  constructor
  · apply (Nat.mul_le_mul_right n (p.trans card_image_le)).trans
    exact occupied fun _ y => ⟨Nat.zero_le _,(trapped y).1,(trapped y).2.1⟩
  apply (Nat.mul_le_mul_right n (q.trans card_image_le)).trans
  apply occupied
  intro t y
  obtain ⟨a,v,_⟩ := mem_filter.mp y
  have := mem_Ico.mp a
  exact ⟨this.1,by omega,v⟩

theorem trap_special (k T n : ℕ) : catalog (traps k T n) n ⊆ special (range (T-n)) n := by
  classical
  intro w h
  obtain ⟨t,p,rfl⟩ := mem_image.mp h
  obtain ⟨q,_,u,y,b⟩ := trapped p
  have e := mem_Ico.mp (mem_filter.mp y).1
  have l : t∈range (T-n) := mem_range.mpr (by omega)
  have a : word t n∈catalog (range (T-n)) n := mem_image.mpr ⟨t,l,rfl⟩
  refine mem_inter.mpr ⟨mem_filter.mpr ⟨a,mem_image.mpr ⟨u,mem_range.mpr e.2,?_⟩⟩,
    mem_filter.mpr ⟨a,mem_image.mpr ⟨t,l,?_⟩⟩⟩
  · rw [last_bit,watch_bit b.observe,b.new]
  rw [last_bit,b.old]

/-- Every factor counted here ends no later than time T, with the
final read at most T-1. -/
def before (T n : ℕ) := catalog (range (T+1-n)) n

lemma one_lost (T n : ℕ) :
    (before T n).card ≤ (catalog (range (T-n)) n).card + 1 := by
  have y : range (T+1-n) ⊆ range (T-n+1) := range_mono (by omega)
  have e := card_le_card (cat_inc y n)
  rw [catalog,catalog,range_add_one,image_insert] at e
  exact e.trans (card_insert_le _ _)

theorem crowded (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    (n-testLength k x)*(x^2-1) ≤ (before T n).card := by
  induction n,l using Nat.le_induction with
  | base => simp
  | succ n l ih =>
    have a := (many_traps z c e l (by omega)).trans (card_le_card (trap_special _ _ _))
    have b := growth (range (T-n)) n
    have v := one_lost T n
    have d := ih (by omega)
    rw [before,show T+1-(n+1)=T-n by omega,
      show n+1-testLength k x=n-testLength k x+1 by omega,Nat.succ_mul]
    by_cases y : x=0
    · simp [y]
    have f : 0 < x^2 := Nat.pow_pos (by omega)
    omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.disjoint_home
#print axioms New18.Room.Flow57.occupied
#print axioms New18.Room.Flow57.two_areas
#print axioms New18.Room.Flow57.trap_special
#print axioms New18.Room.Flow57.crowded
