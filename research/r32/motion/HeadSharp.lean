import HeadTape
/-! Every standard pair has absolute origin (p+q-4)/2. A right-hand
composite that is actually tested saturates the two-time inequality. -/
set_option autoImplicit false
set_option maxHeartbeats 3400000
namespace New18.Head
open Checkpoint (Valid rank)
open Tick (Prior schedule turn)
variable {p q k i j t : ℕ}

theorem located (v : Valid p q) (eq : p+q=2*k+4) :
    ∃ t, run step blank t=pair p q ∧ pos t=(k:ℤ) := by
  induction q using Nat.strong_induction_on generalizing p with
  | ind q ih =>
    have hp := v.1
    have hq := v.2.1
    by_cases a : q=2
    · have h : Prior k := fun n l => v.2.2.2.1 n (by omega)
      rw [a,show p=2*k+2 by omega]
      exact ⟨_,Tick.arrive h,origin h⟩
    have w : Valid (p+1) (q-1) :=
      ⟨by omega,by omega,by omega,fun n l => v.2.2.2.1 n (by omega),
        fun x y h g e => (v.2.2.2.2 x y h g (by omega)).trans (by omega)⟩
    have fail : ¬((p+1).Prime ∧ (q-1).Prime) := by
      rintro ⟨b,c⟩
      have := v.2.2.2.2 _ _ b c (by omega)
      omega
    obtain ⟨s,g,u⟩ := ih (q-1) (by omega) w (by omega)
    have z := turn_fail (by omega) (by omega) fail
    refine ⟨s+turn (p+1) (q-1),?_,?_⟩
    · rw [run_add,g,z.reach,Nat.sub_add_cancel (by omega : 1≤q),Nat.add_sub_cancel]
    rw [pos,shift_add,g,z.net,add_zero]
    exact u

theorem pair_origin (r : run fullStep fullBlank t=fullPair p q) :
    pos t=(rank p q:ℤ) := by
  have v := (Checkpoint.exact_pair p q).mp ⟨t,r⟩
  obtain ⟨s,g,u⟩ := located v (Checkpoint.index_eq v).symm
  rwa [Checkpoint.unique_time r ((full_pair_iff _ _ _).mpr g)]

def beforeO (s : State) (h b : Bool) : Prop :=
  let x := action s h
  let y := action x.2.2 b
  y.2.2=.O → (x.2.1≠y.2.1 → x.1=true) → x.2.1=true ∧ y.2.1=true
instance (s : State) (h b : Bool) : Decidable (beforeO s h b) := by
  unfold beforeO;dsimp only;infer_instance

lemma beforeO_all (s : State) : ∀ h b, beforeO s h b := by cases s <;> decide +kernel

lemma return_pair (r : run step blank (t+2)=pair p q) : pos (t+2) = pos t+2 := by
  have e : run fullStep fullBlank (t+2)=fullPair p q := (full_pair_iff _ _ _).mpr r
  let x := run fullStep fullBlank t
  change fullStep (fullStep x)=fullPair p q at e
  have a : (fullStep (fullStep x)).2 0=true := by rw [e];rfl
  have d : Motion.dir x=true ∧ Motion.dir (fullStep x)=true :=
    beforeO_all x.1 (x.2 0) ((fullStep x).2 0) (congrArg Prod.fst e)
      (fun h => (Motion.return_cell x h).symm.trans a)
  change Motion.move t=true ∧ Motion.move (t+1)=true at d
  rw [pos_step,pos_step,d.1,d.2]
  simp;omega

theorem saturated_turn (hp : p.Prime) (hq : 2≤q) (rq : ¬q.Prime)
    (v : Valid p q) (eq : p+q=2*k+4) :
    ∃ i j, i≤j ∧ pos i=3*(k:ℤ)+7 ∧ pos j=(k:ℤ)-2 := by
  obtain ⟨s,a,w⟩ := located v eq
  have h := turn_fail hp.two_le hq (fun z => rq z.2)
  obtain ⟨u,l,b⟩ := trial_edge hp hq
  have r : run step blank (s+turn p q)=pair (p-1) (q+1) := by rw [run_add,a,h.reach]
  have x : pos (s+turn p q)=(k:ℤ) := by rw [pos,shift_add,a,h.net,add_zero];exact w
  have n := hp.two_le
  have z : 2≤s+turn p q := by rw [turn,ite_eq_left hp,ite_eq_right rq];omega
  set j := s+turn p q-2
  have c : j+2=s+turn p q := by unfold j;omega
  have f := return_pair (t:=j) (p:=p-1) (q:=q+1) (by rwa [c])
  have y : pos (s+u)=3*(k:ℤ)+7 := by
    rw [pos,shift_add,a,b]
    unfold pos at w
    omega
  have g := pos_step (j+1)
  refine ⟨s+u,j,?_,y,by rw [c] at f;omega⟩
  by_contra! no
  by_cases o : s+u=j+2
  · rw [o,c] at y;omega
  rw [show s+u=j+1 by omega] at y
  rw [c] at f
  change pos (j+2) = pos (j+1) + _ at g
  rw [c] at g
  split at g <;> omega

theorem example98 : ∃ i j, i≤j ∧ pos i=148 ∧ pos j=45 := by
  have v : Valid 96 2 :=
    ⟨by decide,by decide,by decide,fun _ l e a => finiteGB e a (by omega),by
      intro a b _ f e
      have := f.two_le
      omega⟩
  have v1 : Valid 95 3 := Checkpoint.decrement v (by decide) (by decide +kernel)
  have v2 : Valid 94 4 := Checkpoint.decrement v1 (by decide) (by decide +kernel)
  have v3 : Valid 93 5 := Checkpoint.decrement v2 (by decide) (by decide +kernel)
  have v4 : Valid 92 6 := Checkpoint.decrement v3 (by decide) (by decide +kernel)
  have v5 : Valid 91 7 := Checkpoint.decrement v4 (by decide) (by decide +kernel)
  have v6 : Valid 90 8 := Checkpoint.decrement v5 (by decide) (by decide +kernel)
  have v7 : Valid 89 9 := Checkpoint.decrement v6 (by decide) (by decide +kernel)
  exact saturated_turn (k:=47) (p:=89) (q:=9) (by decide +kernel) (by decide)
    (by decide +kernel) v7 (by decide)

theorem optimal_intercept (c : ℤ) :
    (∀ i j : ℕ, i≤j → pos i≤3*pos j+c) ↔ 13≤c := by
  constructor
  · intro g
    obtain ⟨i,j,l,u,v⟩ := example98
    have := g i j l;omega
  intro h i j l
  have := retreat l;omega
end New18.Head
#print axioms New18.Head.pair_origin
#print axioms New18.Head.saturated_turn
#print axioms New18.Head.example98
#print axioms New18.Head.optimal_intercept
