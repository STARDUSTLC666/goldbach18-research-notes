import FlowLedger58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow58
open Head Rotor34 Flow41 Orbit31 Control Contact36
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


def lights (v : Token) := (!v.2) && (action v.1 v.2).1
def spark (W : List Token) := (W.filter lights).length

lemma spark_add (U V : List Token) : spark (U++V)=spark U+spark V := by
  simp [spark]

lemma spark_mono (X : Conf) (c : ℤ) (h : i≤j) :
    spark (journal X c i) ≤ spark (journal X c j) := by
  rw [show j=i+(j-i) by omega,Contact36.join,spark_add];omega

lemma spark_idle (n : ℕ) : spark (repetitions n)=0 := by
  induction n with
  | zero => rfl
  | succ n ih => rw [repetitions,List.replicate_succ];exact ih

theorem exact_spark (p r : ℕ) : spark (logWord p r)=p-r := by
  have a (n p : ℕ) : spark (chainWord p n)=n := by
    induction n generalizing p with
    | zero => rfl
    | succ n ih =>
      rw [chainWord,spark_add,ih,missWord,spark_add,spark_idle]
      change 0+1+n=_
      omega
  have y : spark (stopWord r)=0 := by
    unfold stopWord
    split
    · rfl
    rw [spark_add,spark_idle];rfl
  rw [logWord,spark_add,y,a,add_zero]

lemma up_box (hp : 2≤p) (hq : 2≤q) (v : Flow40.tests p q) :
    Box (pair p q) (pair (p+q) 2) (Flow40.ticks p q) 1 (-1) (p+q+5:ℤ) := by
  have a := Flow36.cost_spec hp v.1 [false] (rtape q)
  rw [at_pair] at a
  have b := Flow36.cost_spec hq v.2 (ltape p) (z 2)
  rw [Flow40.ticks,ite_eq_left v.1,ite_eq_left v.2]
  exact ((a.next ((Head.second p q).next b)).next (Head.up hq)).pad
    (by omega) (by intros;repeat' apply And.intro;all_goals omega)

lemma at_unit (q n : ℕ) (h : c < 0) : journal (pair 1 q) c n=[] := by
  apply absent
  intro i _
  by_cases y : i=0
  · rw [y,shift];omega
  rw [after_port q i (by omega)];split <;> omega

lemma ticks_pos (p q : ℕ) : 0 < Flow40.ticks p q := by
  unfold Flow40.ticks
  split
  · split <;> omega
  omega

/-- No further fresh 1 written two cells or more to the left, even
when later rows fail. There is no prior hypothesis on the orbit. -/
theorem silent (a : 1≤p) (b : 2≤q) (h : c ≤ -2) (n : ℕ) :
    spark (journal (pair p q) c n)=0 := by
  induction n using Nat.strong_induction_on generalizing p q c with
  | ind n ih =>
    by_cases y : p=1
    · rw [y,at_unit _ _ (by omega)];rfl
    have d : 2≤p := by omega
    have f := ticks_pos p q
    by_cases v : Flow40.tests p q
    · have w := up_box d b v
      have e := low_empty w (show c < -1 by omega)
      by_cases t : n≤Flow40.ticks p q
      · have := spark_mono (pair p q) c t
        rw [e] at this
        exact Nat.eq_zero_of_le_zero this
      rw [show n=Flow40.ticks p q+(n-Flow40.ticks p q) by omega,split_run w,e,List.nil_append]
      exact ih _ (by omega) (by omega) (by decide) (by omega)
    have w := down_box d b v
    have e : spark (journal (pair p q) c (Flow40.ticks p q))=0 := by
      rcases h.eq_or_lt with rfl|g
      · rw [(miss_visits d b v).2];rfl
      rw [low_empty w g];rfl
    by_cases t : n≤Flow40.ticks p q
    · exact Nat.eq_zero_of_le_zero ((spark_mono _ _ t).trans_eq e)
    rw [show n=Flow40.ticks p q+(n-Flow40.ticks p q) by omega,split_run w,
      spark_add,e,zero_add]
    exact ih _ (by omega) (by omega) (by omega) (by omega)

theorem stable (a : 1≤p) (b : 2≤q) (l : Flow40.march p q ≤ n) :
    spark (journal (pair p q) (-1) n)=
      spark (journal (pair p q) (-1) (Flow40.march p q)) := by
  induction p using Nat.strong_induction_on generalizing q n with
  | ind p ih =>
    by_cases y : p=1
    · rw [y,at_unit _ _ (by decide),at_unit _ _ (by decide)]
    have d : 2≤p := by omega
    rw [Flow40.advance d] at l ⊢
    by_cases v : Flow40.tests p q
    · rw [ite_eq_left v,add_zero] at l ⊢
      rw [show n=Flow40.ticks p q+(n-Flow40.ticks p q) by omega,
        split_run (up_box d b v),spark_add,
        silent (p:=p+q) (q:=2) (by omega) (by decide) (by omega),add_zero]
    rw [ite_eq_right v] at l ⊢
    rw [show n=Flow40.ticks p q+(n-Flow40.ticks p q) by omega,
      split_run (down_box d b v),split_run (down_box d b v),sub_zero,spark_add,spark_add]
    exact congrArg _ (ih (p-1) (by omega) (by omega) (by omega) (by omega))

end New18.Room.Flow58
#print axioms New18.Room.Flow58.silent
#print axioms New18.Room.Flow58.stable
