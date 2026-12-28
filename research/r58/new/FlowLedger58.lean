import FlowBounce58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


variable {r : ℕ}

def charge (W : List Token) := (W.filter Prod.snd).length

lemma charge_add (U V : List Token) : charge (U++V)=charge U+charge V := by
  simp [charge]

lemma charge_idle (n : ℕ) : charge (repetitions n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repetitions,List.replicate_succ];exact ih

lemma charge_mono (X : Conf) (c : ℤ) (h : i≤j) :
    charge (journal X c i) ≤ charge (journal X c j) := by
  rw [show j=i+(j-i) by omega,Contact36.join,charge_add];omega

def chainWord (p : ℕ) : ℕ → List Token
  | 0 => []
  | n+1 => missWord p ++ chainWord (p-1) n

def stopWord (r : ℕ) : List Token :=
  if r=1 then [] else repetitions (visits r) ++ [(.E,false)]

def logWord (p r : ℕ) := chainWord p (p-r) ++ stopWord r

theorem exact_charge (p r : ℕ) : charge (logWord p r)=2*(p-r) := by
  have a (n p : ℕ) : charge (chainWord p n)=2*n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [chainWord,charge_add,ih,missWord,charge_add,charge_idle]
      change 0+2+2*n=_
      omega
  have y : charge (stopWord r)=0 := by
    unfold stopWord
    split
    · rfl
    rw [charge_add,charge_idle];rfl
  rw [logWord,charge_add,y,a,add_zero]

structure Limit (k r : ℕ) : Prop where
  pos : 1 ≤ r
  top : Flow44.maximal k r
  clears : r=1 ∨ Flow40.tests r (other k r)

lemma first_failed (g : Broken k) : Limit k 1 :=
  ⟨le_rfl,fun _ _ a b e v w => (missed g e a b ⟨v,w⟩).elim,Or.inl rfl⟩

lemma first_success (g : Good (k+1)) : ∃ r, k+2 ≤ r ∧ r ≤ 2*k+2 ∧ Limit k r := by
  obtain ⟨p,q,l,u,e,h,a,v⟩ := Flow44.highest k (g k (by omega))
  have := v q p u l (by omega) a h
  exact ⟨p,by omega,by omega,l.trans' (by decide),v,
    Or.inr (by rw [show other k p=q by unfold other;omega];exact ⟨h,a⟩)⟩

lemma down_box (l : 2≤p) (u : 2≤q) (h : ¬Flow40.tests p q) :
    Box (pair p q) (pair (p-1) (q+1)) (Flow40.ticks p q) 0 (-2) (p+q+3:ℤ) := by
  rw [Flow41.ending p q h]
  exact ((reset_box l u h).next (Head.down l)).pad (by omega)
    (by intros;repeat' apply And.intro;all_goals omega)

theorem ledger (g : Limit k r) (l : r ≤ p) (a : p+q=2*k+4) (b : 2≤q) :
    journal (pair p q) (-1) (Flow40.march p q) = logWord p r := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have z := g.pos
    rcases l.eq_or_lt with y|y
    · subst p
      rw [logWord,Nat.sub_self,chainWord,List.nil_append,stopWord]
      by_cases w : r=1
      · rw [ite_eq_left w,w,Flow40.march];rfl
      have h := g.clears.resolve_left w
      rw [show other k r=q by unfold other;omega] at h
      rw [ite_eq_right w,Flow40.advance (by omega),ite_eq_left h,add_zero]
      exact (good_visits (by omega) b h).1
    have h : ¬Flow40.tests p q := fun v =>
      (g.top p q (by omega) b a v.1 v.2).not_gt y
    rw [Flow40.advance (by omega),ite_eq_right h,split_run (down_box (by omega) b h),sub_zero,
      (miss_visits (by omega) b h).1,ih (p-1) (by omega) (by omega) (by omega) (by omega),
      logWord,logWord,show p-r=p-1-r+1 by omega,chainWord,List.append_assoc]

end New18.Room.Flow58
#print axioms New18.Room.Flow58.exact_charge
#print axioms New18.Room.Flow58.first_failed
#print axioms New18.Room.Flow58.first_success
#print axioms New18.Room.Flow58.ledger
