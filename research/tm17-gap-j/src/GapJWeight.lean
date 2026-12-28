import GapJResult
/-!
# Exact increase in the total number of ones at every sufficiently late phase

For synchronized reads, both copies perform the same write. Therefore the
difference in their total numbers of ones stays constant until the first
possible read outside the ray of agreement. Each sufficiently late round
has a common ray longer than the duration of a full round.
-/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Gap.J

noncomputable def weight (x : Config 17) : ℕ := {i : ℤ | x.2 i=true}.ncard

theorem weightAfterMove (x : Tape 17) (m : Move 17) :
    weight (view (moveTape x m))+(if x.here then 1 else 0)=
      weight (view x)+(if m.1 then 1 else 0) := by
  unfold weight
  rw [markedView,markedView]
  obtain ⟨w,d,s⟩ := m
  cases d with
  | false =>
    cases e : x.left <;> simp [moveTape,e,List.count_cons] <;> omega
  | true =>
    cases e : x.right <;> simp [moveTape,e,List.count_cons] <;> omega

private theorem usedMove {M : Machine 17} {x : Tape 17} {a : Config 17}
    (h : step M (view x)=some a) :
    ∃ m, act M x.s x.here=some m ∧ view (moveTape x m)=a := by
  unfold step at h
  obtain ⟨⟨w,d,s⟩,hact,value⟩ := Option.map_eq_some_iff.mp h
  exact ⟨(w,d,s),hact,(moveTape_view x (w,d,s)).trans value⟩

theorem weightRay {M : Machine 17} {t k : ℕ} {x y : Tape 17} {a b : Config 17}
    (ray : Ray t (view x) (view y))
    (eq : weight (view y)=weight (view x)+k)
    (xa : run M (view x) t=some a) (yb : run M (view y) t=some b) :
    weight b=weight a+k := by
  induction t generalizing x y with
  | zero =>
    obtain rfl := Option.some.inj xa
    obtain rfl := Option.some.inj yb
    exact eq
  | succ t ih =>
    rw [Nat.add_comm t 1,run_add] at xa yb
    change (step M (view x)).bind (fun z => run M z t)=some a at xa
    change (step M (view y)).bind (fun z => run M z t)=some b at yb
    obtain ⟨u,hx,px⟩ := Option.bind_eq_some_iff.mp xa
    obtain ⟨v,hy,py⟩ := Option.bind_eq_some_iff.mp yb
    obtain ⟨m,gx,rfl⟩ := usedMove hx
    obtain ⟨n,gy,rfl⟩ := usedMove hy
    have state : x.s=y.s := ray.1
    have read : x.here=y.here := ray.2 0 (by omega)
    rw [state,read,gy] at gx
    obtain rfl := Option.some.inj gx
    refine ih (ray.next hx hy) ?_ px py
    have ex := weightAfterMove x n
    have ey := weightAfterMove y n
    rw [read] at ex
    omega

theorem weightAddition (t : ℕ) (late : threshold 0≤t) :
    ∃ x y, run published (blank 0) t=some x ∧
      run published (blank 0) (t+193526)=some y ∧ weight y=weight x+56 := by
  rw [agreement]
  let n := (t-88)/193526
  let d := (t-88)%193526
  have dt : t=clock n+d := by
    unfold threshold clock at late
    unfold clock n d
    omega
  have bound : d≤7+58*n := by
    unfold threshold clock at late
    unfold n d
    omega
  obtain ⟨x,hx⟩ := zeroLive t
  obtain ⟨y,hy⟩ := zeroLive (t+193526)
  refine ⟨x,y,hx,hy,?_⟩
  have dt' : t+193526=clock (n+1)+d := by unfold clock at dt ⊢;omega
  rw [dt,run_add,clockZero,Option.bind_some] at hx
  rw [dt',run_add,clockZero,Option.bind_some] at hy
  have start : weight (entry 5 2 (pile (n+1)))=weight (entry 5 2 (pile n))+56 := by
    unfold weight
    rw [marks,marks];omega
  exact weightRay ((atRound n).shrink bound) start hx hy

end TM17.Gap.J
#print axioms TM17.Gap.J.weightAfterMove
#print axioms TM17.Gap.J.weightRay
#print axioms TM17.Gap.J.weightAddition
