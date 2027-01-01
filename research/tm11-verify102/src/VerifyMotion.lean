import VerifyLimit
/-! At every completed test, every cell has its original value, including
the cells on the infinite unvisited suffix. Only the viewpoint has moved. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Verify
variable {f : ℕ → ℕ} {k t n a : ℕ}

theorem moveOne (s q : Fin 11) (b : Bool) (l r : Bits) (i : ℤ) :
    (view (R q (b::l) r)).2 i=(view (R s l (b::r))).2 (i+1) := by
  have h := congrArg (fun x : Config 11 => x.2 i)
    (moveTape_view (R s l (b::r)) (b,true,q))
  change (view (R q (b::l) r)).2 i=
      if i+1=0 then b else (view (R s l (b::r))).2 (i+1) at h
  rw [h]
  split
  · next hi => rw [hi];rfl
  rfl

theorem moveZero (s q : Fin 11) (n : ℕ) (l r : Bits) (i : ℤ) :
    (view (R q (zero n l) r)).2 i=(view (R s l (zero n r))).2 (i+n) := by
  induction n generalizing l with
  | zero => rw [Int.natCast_zero,add_zero];rfl
  | succ n ih =>
    unfold zero
    rw [←rep_push,ih (false::l),rep_succ,moveOne s s,
        show i+(n:ℤ)+1=i+((n+1:ℕ):ℤ) by omega]

theorem frameShift (n : ℕ) (l r : Bits) (i : ℤ) :
    (view (start (frame n l) r)).2 i=(view (start l (frame n r))).2 (i+(n+2:ℕ)) := by
  unfold start frame
  rw [moveOne 0 0,moveZero 0 0,show i+1+((n+1:ℕ):ℤ)=i+((n+2:ℕ):ℤ) by omega]

theorem gateShift (ha : a≤n) (l r : Bits) (i : ℤ) :
    (view (gate n a l r)).2 i=
      (view (start l (frame n r))).2 (i+(n-a+1:ℕ)) := by
  unfold gate start frame
  rw [moveZero 0 3]
  unfold zero
  rw [rep_add,show n-a+1+a=n+1 by omega]

theorem feedShift (xs : List ℕ) (l r : Bits) (i : ℤ) :
    (view (start (hist xs l) r)).2 i=
      (view (start l (feed xs r))).2 (i+(xs.sum+2*xs.length:ℕ)) := by
  induction xs generalizing l with
  | nil => simp only [hist,feed,List.sum_nil,List.length_nil,mul_zero,
      Int.natCast_zero,add_zero]
  | cons n xs ih =>
    rw [hist,ih,frameShift,feed,List.sum_cons,List.length_cons]
    apply congrArg (view (start l (frame n (feed xs r)))).2
    omega

def shifted (f : ℕ → ℕ) (s : Fin 11) (d : ℕ) : Config 11 :=
  (s,fun i => (stream f).2 (i+d))

theorem liftMotion (s : Fin 11) (d : ℕ)
    (path : ∀ r, run table (view (start [] (feed (batches f k) r))) t =
      some (s,fun i => (view (start [] (feed (batches f k) r))).2 (i+d))) :
    run table (stream f) t=some (shifted f s d) := by
  have per (a : ℕ) :
      ∃ z, run table (stream f) t=some z ∧ Near (shifted f s d) z a := by
    let j := k+(a+t+d)
    have big : a+t+d≤base f j := (show a+t+d≤j by unfold j;omega).trans (baseLarge f j)
    obtain ⟨xs,e⟩ := partialBatches f k (a+t+d)
    change batches f j=batches f k++xs at e
    have g : run table (input (batches f j)) t=
        some (s,fun i => (input (batches f j)).2 (i+d)) := by
      unfold input
      rw [e,feedJoin]
      exact path _
    have near : Near (input (batches f j)) (stream f) (a+t) :=
      ⟨rfl,fun i hi => (agree f j i (by omega)).symm⟩
    obtain ⟨z,eq,sim⟩ := forward table near g
    refine ⟨z,eq,sim.1,?_⟩
    intro i hi
    exact (agree f j (i+d) (by omega)).trans (sim.2 _ hi)
  obtain ⟨z,eq,h⟩ := per 0
  rw [eq]
  apply congrArg some
  apply Prod.ext
  · exact h.1.symm
  funext i
  obtain ⟨w,e,g⟩ := per (i.toNat+1)
  rw [eq] at e
  cases e
  exact (g.2 _ (by omega)).symm

def clock (f : ℕ → ℕ) (k : ℕ) := ticks (batches f k)
def Ready (f : ℕ → ℕ) (k : ℕ) := ∀ j<k, (f j).Prime

theorem cleanBefore (h : Ready f k) : clean (batches f k) := by
  intro n hn
  obtain ⟨i,lt,rfl⟩ := (blockMember f k n).mp hn
  exact h _ lt

theorem completed (h : Ready f k) :
    run table (stream f) (clock f k)=some (shifted f 0 (base f k)) := by
  apply liftMotion (k:=k)
  intro r
  unfold clock
  rw [iterate_sound (passes (cleanBefore h) [] r)]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  have eq := feedShift (batches f k) [] r i
  rw [blockLength] at eq
  exact eq

open Split (mark Marker)
def elapsed (f : ℕ → ℕ) (k : ℕ) := clock f k+cost (f k)
def offset (f : ℕ → ℕ) (k : ℕ) := base f k+(f k-mark (f k)+1)

theorem inspected (h : Ready f k) (v : 2≤f k) :
    run table (stream f) (elapsed f k)=some (shifted f 3 (offset f k)) := by
  apply liftMotion (k:=k+1)
  intro r
  rw [batches,feedJoin,feed,feed]
  unfold elapsed clock
  rw [iterate_sound ((passes (cleanBefore h) [] _).plus (check v _ r))]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  have lo := (test v [] []).1.proper
  change (view (gate _ _ _ _)).2 i=_
  rw [gateShift (by omega),feedShift,blockLength]
  unfold offset base
  apply congrArg (view (start [] (feed (batches f k) (frame (f k) r)))).2
  omega

end TM17.Verify
#print axioms TM17.Verify.completed
#print axioms TM17.Verify.inspected
