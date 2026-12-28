import Moves68
/-! Every legal pair is aperiodic for this controller. The proof does
not assume an analogue of Goldbach for the wheel. If a pair recurred,
its successor pairs could not halt, so their total would grow without
bound inside one finite period. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Wheel
variable {v : Bool} {p q a b i j t : ℕ}
variable {M : Machine 17} {x y z : Config 17}

lemma append (h : run M x i=some y) (g : run M y j=some z) :
    run M x (i+j)=some z := by
  rw [run_add,h]
  exact g

lemma propagate (c : run M x t=some x) (h : run M x i=some y) :
    run M y t=some y := by
  have u := append c h
  rw [Nat.add_comm,run_add,h] at u
  exact u

lemma before (c : run M x t=some x) (pos : 0<t) (h : run M x i=some y) :
    ∃ j, j<t ∧ run M x j=some y := by
  induction i using Nat.strong_induction_on with
  | ind i ih =>
    by_cases e : i<t
    · exact ⟨i,e,h⟩
    rw [show i=t+(i-t) by omega,run_add,c] at h
    exact ih (i-t) (by omega) h

lemma noMove (g : step M x=none) (ht : 0<t) : run M x t=none := by
  rw [show t=1+(t-1) by omega,run_add]
  change (step M x).bind _=none
  rw [g];rfl

lemma later (halted : step M y=none) (h : run M x i=some y) (g : run M x j=some z) :
    j≤i := by
  by_contra! lt
  rw [show j=i+(j-i) by omega,run_add,h] at g
  change run M y (j-i)=some z at g
  rw [noMove halted (by omega)] at g
  contradiction

def Bound (x : Config 17) (b : ℕ) : Prop := ∀ j : ℤ, (b:ℤ)<j → x.2 j=false

lemma growth (g : step M x=some y) (h : Bound x b) : Bound y (b+1) := by
  obtain ⟨⟨w,d,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro j ht
  change (if j+(if d then (1:ℤ) else -1)=0 then w else x.2 (j+(if d then 1 else -1)))=false
  cases d <;> simp only [Bool.false_eq_true, ite_false, ite_true] <;>
    rw [ite_eq_right (by omega)] <;> apply h <;> omega

lemma bounded (g : run M x i=some y) (h : Bound x b) : Bound y (b+i) := by
  induction i generalizing y with
  | zero => rw [←Option.some.inj g];exact h
  | succ i ih =>
    change (run M x i).bind (step M)=some y at g
    obtain ⟨u,e,f⟩ := Option.bind_eq_some_iff.mp g
    exact growth f (ih e)

lemma travel (g : run M (C p q) i=some (C a b)) : a+b≤p+q+i := by
  have h : Bound (C p q) (p+q+2) := by
    intro j lt
    apply decide_eq_false;omega
  have high : (C a b).2 (a+b+2 : ℤ)=true := by apply decide_eq_true;omega
  by_contra! gt
  rw [bounded g h _ (by omega)] at high
  contradiction

/-- Descend until the unit input or the first pair passing both tests.
The delay before a promotion is at least the cost of a direct hit. -/
theorem alternative (v : Bool) (hp : 1≤p) (hq : 2≤q) :
    reaches (table v) (C p q) (H (p+q)) ∨
    ∃ t, 2*(p+q)+13≤t ∧ run (table v) (C p q) t=some (C (p+q) 2) := by
  induction p generalizing q with
  | zero => omega
  | succ p ih =>
    by_cases small : p=0
    · subst p
      left
      rw [show 0+1+q=q+1 by omega]
      exact ⟨2,by decide,unit v q⟩
    by_cases pass : passes (p+1) ∧ passes q
    · exact .inr ⟨_,le_rfl,promote v (by omega) hq pass.1 pass.2⟩
    have stepDown : reaches (table v) (C (p+1) q) (C p (q+1)) :=
      drop v (by omega : 2≤p+1) hq pass
    have cont := ih (by omega) (by omega : 2≤q+1)
    rw [show p+(q+1)=p+1+q by omega] at cont
    rcases cont with stop|⟨n,hn,u⟩
    · exact .inl (stepDown.trans stop)
    obtain ⟨m,_,g⟩ := stepDown
    exact .inr ⟨m+n,by omega,append g u⟩

lemma growIfCycle (hp : 1≤p) (hq : 2≤q) (pos : 0<t)
    (c : run (table v) (C p q) t=some (C p q)) :
    reaches (table v) (C p q) (C (p+q) 2) := by
  rcases alternative v hp hq with ⟨m,_,h⟩|⟨m,hm,h⟩
  · have r := propagate c h
    rw [noMove (halt v (p+q)) pos] at r
    contradiction
  exact ⟨m,by omega,h⟩

theorem aperiodic (v : Bool) (hp : 1≤p) (hq : 2≤q) :
    ¬reaches (table v) (C p q) (C p q) := by
  rintro ⟨t,pos,c⟩
  have high (m : ℕ) : reaches (table v) (C p q) (C (p+q+2*m) 2) := by
    induction m with
    | zero => exact growIfCycle hp hq pos c
    | succ m ih =>
      have earlier := ih
      obtain ⟨i,_,path⟩ := earlier
      have s := growIfCycle (by omega : 1≤p+q+2*m) (by decide : 2≤2) pos (propagate c path)
      rw [show p+q+2*m+2=p+q+2*(m+1) by omega] at s
      exact ih.trans s
  obtain ⟨_,_,u⟩ := high t
  obtain ⟨j,lt,h⟩ := before c pos u
  have := travel h
  omega

end TM17.Wheel
#print axioms TM17.Wheel.alternative
#print axioms TM17.Wheel.aperiodic
