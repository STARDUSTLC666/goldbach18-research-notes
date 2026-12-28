import FlowRidge57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q L x T : ℕ}


variable {v : ℕ} {W : Tape}

def watch (t n : ℕ) := fun i : Fin n => (pos (t+i.val),visit (t+i.val))

lemma on_list (t : ℕ) : visit t=Contact36.mark t := by
  rw [visit,full_run];rfl

lemma same_symbol (h : word t n=word u n) (l : i<n) :
    (visit (t+i)).2=(visit (u+i)).2 := by
  have y := congrArg (fun w : Tape => w[i]?) h
  rw [List.getElem?_eq_getElem (by rw [word_size];exact l),
    List.getElem?_eq_getElem (by rw [word_size];exact l),observed l,observed l] at y
  exact Option.some.inj y

theorem identical (h : word t n=word u n) (e : pos t=pos u)
    (a : (visit t).1=(visit u).1) :
    ∀ i<n, pos (t+i)=pos (u+i) ∧ visit (t+i)=visit (u+i) := by
  intro i l
  induction i with
  | zero => exact ⟨e,Prod.ext a (same_symbol h l)⟩
  | succ i ih =>
    obtain ⟨w,d⟩ := ih (by omega)
    refine ⟨?_,Prod.ext ?_ (same_symbol h l)⟩
    · rw [←Nat.add_assoc,←Nat.add_assoc u,step_dir,step_dir,dir,dir,d,w]
    rw [←Nat.add_assoc,←Nat.add_assoc u,on_list,on_list,Blink46.state,Blink46.state,
      ←on_list,←on_list (u+i),d]

lemma watch_bit (e : watch t n=watch u n) : word t n=word u n := by
  apply equal_word
  intro i h
  exact congrArg (fun p : ℤ × State × Bool => p.2.2) (congrFun e ⟨i,h⟩)

lemma window_back (h : word t n=word u n) (l : m≤n) :
    word (t+(n-m)) m=word (u+(n-m)) m := by
  apply equal_word
  intro i a
  rw [Nat.add_assoc,Nat.add_assoc u]
  exact same_symbol h (by omega)

lemma end_word (h : word t n=W++wave s b) (v : m ≤ (wave s b).length) :
    word (t+(n-m)) m=branch s b m := by
  have a := congrArg List.length h
  rw [word_size,List.length_append] at a
  rw [word,run_add,←after_drop,Nat.sub_add_cancel (show m≤n by omega)]
  change (word t n).drop (n-m)=_
  rw [h,show n-m=W.length+((wave s b).length-m) by omega,
    ←List.drop_drop,List.drop_left]
  rfl

structure SweepRecord (k s b u t : ℕ) (W : Tape) : Prop where
  seen : word t (spanTime s b)=W++wave s b
  initial : visit t=(.I,true)
  beginPos : pos t=(k:ℤ)+s-1
  terminal : visit (t+spanTime s b)=(.I,decide (0 < u))
  endPos : pos (t+spanTime s b)=(k:ℤ)-1

theorem records (p : 0 < s) (b : ℕ) :
    ∃ W, ∀ r j u k, Cell r j → 2*j=2*s+b+u → u ≤ b → r+u=k →
      ∃ t, later r j ≤ t ∧ t+spanTime s b < later r j + drag j ∧ SweepRecord k s b u t W := by
  obtain ⟨W,w,y⟩ := ridge p b
  refine ⟨W,?_⟩
  intro r j u k v e h z
  obtain ⟨t,a,d,g⟩ := mount_at v e p h
  obtain ⟨q,f⟩ := y (Flow54.tail r j) u
  rw [w] at f
  refine ⟨t,a,d,?_,g.stamp.trans (mount_state _ _ _ p),g.head.trans (by omega),?_,?_⟩
  · rw [word,g.config,←w,q.seen]
  · rw [on_list,Contact36.mark,run_add,g.config,←w,q.endAt,foot_bit]
  rw [Span47.follow g,f];omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.identical
#print axioms New18.Room.Flow57.watch_bit
#print axioms New18.Room.Flow57.end_word
#print axioms New18.Room.Flow57.records
