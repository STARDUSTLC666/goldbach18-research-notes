import FlowArea57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


theorem local_pair (z : short T) (c : pos T=k) (e : 8*x ≤ k) (d : (i,b)∈targets x)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    ∃ t, word t n∈special (Ico (Flow54.start k) (T-n)) n ∧ word (t+(n-testLength k x)) (testLength k x)=
      branch (level k i b) (2*b) (testLength k x) := by
  classical
  obtain ⟨i1,i2,b1,b2,p,_,m,_,a⟩ := geometry e d
  have y := (short_iff _).mp z
  have f := Flow54.forced y (by decide) c
  have g := Flow54.unique_echo y (Flow54.simultaneous f (by decide : 0 < 1) (by omega)).1 (by decide)
  let s := level k i b
  let r := k-2*i
  let j := k-3*i
  have hr : 0 < r ∧ r<k := by unfold r;omega
  have hj : 1 < j ∧ j<k := by unfold j;omega
  have u := failed f hr.1 hr.2.le
  have v := failed f (show 0 < j by omega) hj.2.le
  obtain ⟨W,w⟩ := records p (2*b)
  obtain ⟨t,l0,q,old⟩ := w k r (2*i) (k+2*i) u (by unfold level r;omega)
    (by omega) rfl
  obtain ⟨t',l',q',late⟩ := w k j 0 k v (by unfold level j;omega) (by omega) (by omega)
  let N := spanTime s (2*b)
  have hn : n≤N := h.trans a
  have t1 : Flow54.start k ≤ later k j := by unfold Flow54.start later atRow;omega
  have t2 : Flow54.start k ≤ later k r := by unfold Flow54.start later atRow;omega
  have t3 := ordered (show 0<1 by decide) hj.1 hj.2.le
  have t4 := ordered (show 0<1 by decide) (show 1<r by unfold r;omega) hr.2.le
  have d1 : t+(N-n)∈Ico (Flow54.start k) (T-n) :=
    mem_Ico.mpr ⟨by omega,by unfold N s;omega⟩
  have d2 : t'+(N-n)∈Ico (Flow54.start k) (T-n) :=
    mem_Ico.mpr ⟨by omega,by unfold N s;omega⟩
  have w1 : word (t+(N-n)) n∈catalog (Ico (Flow54.start k) (T-n)) n :=
    mem_image.mpr ⟨_,d1,rfl⟩
  have w2 := window_back (old.seen.trans late.seen.symm) hn
  refine ⟨t+(N-n),mem_inter.mpr ⟨mem_filter.mpr ⟨w1,mem_image.mpr ⟨_,d2,?_⟩⟩,
    mem_filter.mpr ⟨w1,mem_image.mpr ⟨_,d1,?_⟩⟩⟩,?_⟩
  · change word (t'+(spanTime (level k i b) (2*b)-n)) (n+1)=_
    rw [last_bit,←w2,Nat.add_assoc t',Nat.sub_add_cancel hn,late.terminal]
    rfl
  · change word (t+(spanTime (level k i b) (2*b)-n)) (n+1)=_
    rw [last_bit,Nat.add_assoc t,Nat.sub_add_cancel hn,old.terminal,
      decide_eq_true (show 0 < 2*i by omega)]
  rw [Nat.add_assoc,show N-n+(n-testLength k x)=N-testLength k x by omega]
  exact end_word old.seen m

theorem local_specials (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    x^2 ≤ (special (Ico (Flow54.start k) (T-n)) n).card := by
  classical
  have w : ∀ p : ℕ × ℕ, p∈targets x →
      ∃ t, word t n∈special (Ico (Flow54.start k) (T-n)) n ∧ word (t+(n-testLength k x)) (testLength k x)=
        branch (level k p.1 p.2) (2*p.2) (testLength k x) := by
    rintro ⟨i,b⟩ d
    exact local_pair z c e d l h
  choose! t a b using w
  have g : (targets x).card=x^2 := by
    rw [targets,card_product,Nat.card_Icc,Nat.card_Ico,
      show x+1-1=x by omega,show 2*x-x=x by omega,pow_two]
  rw [←g]
  apply card_le_card_of_injOn (fun p => word (t p) n)
  · intro p u
    exact a p u
  rintro ⟨i,q⟩ d ⟨j,r⟩ f eq
  have u := window_back eq l
  rw [b _ d,b _ f] at u
  obtain ⟨v,y⟩ := Flow57.decode (geometry e d).2.2.2.2.2.1 (geometry e f).2.2.2.2.2.1 u
  have := (geometry e d).2.2.2.2.1
  have := (geometry e f).2.2.2.2.1
  unfold level at *
  exact Prod.ext (show i=j by omega) (show q=r by omega)

def segment (k T n : ℕ) := catalog (Ico (Flow54.start k) (T+1-n)) n

lemma local_lost (k T n : ℕ) :
    (segment k T n).card ≤ (catalog (Ico (Flow54.start k) (T-n)) n).card + 1 := by
  have y : Ico (Flow54.start k) (T+1-n) ⊆ insert (T-n) (Ico (Flow54.start k) (T-n)) := by
    intro i h
    simp only [mem_insert,mem_Ico] at *
    omega
  have d := card_le_card (cat_inc y n)
  rw [catalog,catalog,image_insert] at d
  exact d.trans (card_insert_le _ _)

theorem local_crowded (z : short T) (c : pos T=k) (e : 8*x ≤ k)
    (l : testLength k x ≤ n) (h : n ≤ k^2/2) :
    (n-testLength k x)*(x^2-1) ≤ (segment k T n).card := by
  induction n,l using Nat.le_induction with
  | base => simp
  | succ n l ih =>
    have a := local_specials z c e l (by omega)
    have b := growth (Ico (Flow54.start k) (T-n)) n
    have v := local_lost k T n
    have d := ih (by omega)
    rw [segment,show T+1-(n+1)=T-n by omega,
      show n+1-testLength k x=n-testLength k x+1 by omega,Nat.succ_mul]
    by_cases y : x=0
    · simp [y]
    have f : 0 < x^2 := Nat.pow_pos (by omega)
    omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.local_pair
#print axioms New18.Room.Flow57.local_specials
#print axioms New18.Room.Flow57.local_crowded
