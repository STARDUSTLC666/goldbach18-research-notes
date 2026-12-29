import TwigRows
/-! Every odd composite input reaches either the short stop or a row
whose sum is two larger than that of the last two prime fields. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Twig

variable {n p q t : ℕ} {ps : List ℕ}

theorem Chain.add (h : Chain n ps t) (near : Nearest p t) (eq : t=p+q+1) :
    Chain n (ps ++ [p]) q := by
  induction h with
  | done => exact Chain.more near eq (Chain.done q)
  | more a b _ ih => exact Chain.more a b (ih near eq)

theorem saveEnd (ps : List ℕ) (p : ℕ) (l : Bits) :
    save (ps++[p]) l=frame p (save ps l) := by
  induction ps generalizing l with
  | nil => rfl
  | cons _ _ ih => exact ih _

theorem classify (large : 3≤n) (odd : n%2=1) (bad : ¬n.Prime) :
    (∃ ps, Chain n ps 1) ∨
    (∃ ps p q, Chain n (ps++[p]) q ∧ Nat.Prime p ∧ Nat.Prime q ∧ 3≤q ∧ 2∣p+q) := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    obtain ⟨p,u,h,eq,op,ou,ge,lt,_⟩ := splitOdd large odd bad
    by_cases small : u=1
    · subst u
      exact Or.inl ⟨[p],Chain.more h eq (Chain.done 1)⟩
    by_cases prime : u.Prime
    · exact Or.inr ⟨[],p,u,Chain.more h eq (Chain.done _),h.prime,prime,by omega,by omega⟩
    rcases ih u lt (by omega) ou prime with ⟨ps,g⟩|⟨ps,a,b,g,ha,hb,le,ev⟩
    · exact Or.inl ⟨p::ps,Chain.more h eq g⟩
    exact Or.inr ⟨p::ps,a,b,Chain.more h eq g,ha,hb,le,ev⟩

theorem stopAfter (h : Chain n ps 1) :
    ∃ u, n+32≤u ∧ run machine (seed n) u=some (view (finish (save ps []) [])) ∧
      run machine (seed n) (u+1)=none := by
  obtain ⟨t,ge,g⟩ := h.launch (allZero_zero 2 allZero_nil)
  have a : run machine (seed n) (t+39)=some (view (finish (save ps []) [])) := by
    rw [run_add,g]
    exact iterate_sound (short (save ps []) [])
  refine ⟨t+39,by omega,a,?_⟩
  rw [run_add,a]
  rfl

theorem riseAfter (h : Chain n (ps++[p]) q) (hq : q.Prime) (ge : 3≤q) (ev : 2∣p+q) :
    ∃ u v, n+3<u ∧ u<v ∧
      run machine (seed n) u=some (view (accepted p q (save ps []) (more []))) ∧
      run machine (seed n) v=some (view (point (p+q-1) 3 (save ps []) [])) := by
  let l := save ps []
  obtain ⟨t,lo,g⟩ := h.launch (allZero_zero 3 allZero_nil)
  rw [saveEnd] at g
  obtain ⟨i,hi,b⟩ := lastPrime hq (frame p l) (zero 3 [])
  have a : run machine (seed n) (t+i)=some (view (accepted p q l (more []))) := by
    rw [run_add,g]
    exact iterate_sound b
  obtain ⟨x,_,_,_,_,last⟩ := restore p ge ev l
  have c := (reload p ge l []).plus (last [])
  refine ⟨t+i,t+i+(6+restoreTime p q x),by omega,by omega,a,?_⟩
  rw [run_add,a]
  exact iterate_sound c

theorem oddComposite (large : 3≤n) (odd : n%2=1) (bad : ¬n.Prime) :
    (∃ ps u, Chain n ps 1 ∧ n+32≤u ∧
      run machine (seed n) u=some (view (finish (save ps []) [])) ∧
      run machine (seed n) (u+1)=none) ∨
    (∃ ps p q u v, Chain n (ps++[p]) q ∧ Nat.Prime p ∧ Nat.Prime q ∧ 3≤q ∧ 2∣p+q ∧
      n+3<u ∧ u<v ∧
      run machine (seed n) u=some (view (accepted p q (save ps []) (more []))) ∧
      run machine (seed n) v=some (view (point (p+q-1) 3 (save ps []) []))) := by
  rcases classify large odd bad with ⟨ps,h⟩|⟨ps,p,q,h,hp,hq,ge,ev⟩
  · obtain ⟨u,lo,a,b⟩ := stopAfter h
    exact Or.inl ⟨ps,u,h,lo,a,b⟩
  obtain ⟨u,v,lo,lt,a,b⟩ := riseAfter h hq ge ev
  exact Or.inr ⟨ps,p,q,u,v,h,hp,hq,ge,ev,lo,lt,a,b⟩

end TM17.Twig
#print axioms TM17.Twig.classify
#print axioms TM17.Twig.riseAfter
#print axioms TM17.Twig.oddComposite
