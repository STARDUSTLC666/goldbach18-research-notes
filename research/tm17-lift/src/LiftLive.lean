import LiftRun
/-! Arbitrarily far marked cells, hence no blank-tape halting or repetitions. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Lift

variable {x : Frame}

theorem Frame.grow {x : Frame} (h : x.valid) :
    ∃ y : Frame, y.valid ∧ reaches board x.config y.config ∧
      x.total < y.total ∧ y.total ≤ 2*y.p := by
  by_cases prime : x.p.Prime
  · exact ⟨x.next,Frame.closed h,Frame.moves h,(Frame.progress h).1 prime⟩
  obtain ⟨eq,lt⟩ := (Frame.progress h).2 prime
  obtain ⟨y,hv,r,larger,bal⟩ := Frame.grow (Frame.closed h)
  exact ⟨y,hv,(Frame.moves h).trans r,by omega,bal⟩
termination_by x.p

theorem far (n : ℕ) : ∃ y : Frame, y.valid ∧ reaches board (blank 0) y.config ∧
    n≤y.total ∧ y.total ≤ 2*y.p := by
  induction n with
  | zero =>
    exact ⟨first,by unfold Frame.valid Frame.q first;decide,
      ⟨510,by decide,boot⟩,Nat.zero_le _,by decide⟩
  | succ n ih =>
    obtain ⟨x,hv,r,le,_⟩ := ih
    obtain ⟨y,v,s,larger,bal⟩ := Frame.grow hv
    exact ⟨y,v,r.trans s,by omega,bal⟩

theorem Frame.leftMark (h : x.valid) : x.config.2 (-(x.p:ℤ))=true := by
  have a := h.1
  rw [show -(x.p:ℤ)=Int.negSucc (x.p-1) by omega]
  change (rep false (x.p-2+1) (true::true::false::false::false::[]))[x.p-1]?.getD false=true
  rw [read_rep,show x.p-2+1=x.p-1 by omega,Nat.sub_self]
  exact Or.inr ⟨le_rfl,rfl⟩

/-- The leftmost possible nonzero cell after t moves is at relative index −t. -/
theorem light {k : ℕ} (M : Machine k) (s : Fin k) {c : Config k} {t : ℕ}
    (g : run M (blank s) t = some c) (i : ℤ) (lt : i < -(t:ℤ)) :
    c.2 i=false := by
  induction t generalizing c i with
  | zero =>
    change some (blank s)=some c at g
    obtain rfl := Option.some.inj g
    rfl
  | succ t ih =>
    change (run M (blank s) t).bind (step M)=some c at g
    obtain ⟨d,past,st⟩ := Option.bind_eq_some_iff.mp g
    unfold step at st
    obtain ⟨⟨b,right,q⟩,_,rfl⟩ := Option.map_eq_some_iff.mp st
    have e : i+(if right then (1:ℤ) else -1) < -(t:ℤ) := by split <;> omega
    change (if i+(if right then (1:ℤ) else -1)=0 then b
      else d.2 (i+(if right then (1:ℤ) else -1)))=false
    rw [ite_eq_right (by omega)]
    exact ih past _ e

theorem distant (n : ℕ) :
    ∃ x : Frame, n < x.p ∧ x.valid ∧ reaches board (blank 0) x.config := by
  obtain ⟨x,v,r,le,bal⟩ := far (2*n+1)
  exact ⟨x,by omega,v,r⟩

theorem lower (h : x.valid) {t : ℕ} (e : run board (blank 0) t=some x.config) :
    x.p≤t := by
  by_contra! lt
  exact Bool.false_ne_true ((light _ _ e (-(x.p:ℤ)) (by omega)).symm.trans (Frame.leftMark h))

theorem alive (n : ℕ) : ∃ c, run board (blank 0) n=some c := by
  obtain ⟨x,l,v,⟨t,_,g⟩⟩ := distant n
  have b := lower v g
  rw [show t=n+(t-n) by omega,run_add] at g
  obtain ⟨c,hc,_⟩ := Option.bind_eq_some_iff.mp g
  exact ⟨c,hc⟩

theorem noHalt {n : ℕ} {x : Config 17} (e : run board (blank 0) n=some x) :
    step board x≠none := by
  obtain ⟨c,hc⟩ := alive (n+1)
  change (run board (blank 0) n).bind (step board)=some c at hc
  rw [e,Option.bind_some] at hc
  rw [hc]
  exact Option.some_ne_none _

theorem periodic {k : ℕ} {M : Machine k} {c : Config k} {i j : ℕ} (lt : i<j)
    (e : run M c i=run M c j) (t : ℕ) : ∃ u, u<j ∧ run M c u=run M c t := by
  induction t using Nat.strong_induction_on with
  | ind t ih =>
    by_cases small : t<j
    · exact ⟨t,small,rfl⟩
    obtain ⟨u,b,g⟩ := ih (i+(t-j)) (by omega)
    refine ⟨u,b,g.trans ?_⟩
    have eq : run M c (i+(t-j))=run M c (j+(t-j)) := by
      rw [run_add,run_add M c j,e]
    rwa [show j+(t-j)=t by omega] at eq

theorem noRepeat {i j : ℕ} (lt : i<j) : run board (blank 0) i≠run board (blank 0) j := by
  intro eq
  obtain ⟨x,l,v,⟨t,_,g⟩⟩ := distant j
  obtain ⟨u,b,h⟩ := periodic lt eq t
  have bound := lower v (h.trans g)
  omega

end TM17.Lift
#print axioms TM17.Lift.distant
#print axioms TM17.Lift.alive
#print axioms TM17.Lift.noHalt
#print axioms TM17.Lift.noRepeat
