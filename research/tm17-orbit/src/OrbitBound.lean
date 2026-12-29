import OrbitSeed
/-! Adapted from R83 LadderGrowth. Repetition bounds both sides of every
future tape. An exhausted row has a visible rightmost one. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Orbit17
variable {t b n : ℕ} {c d : Config 17}

def Bound (c : Config 17) (b : ℕ) : Prop :=
  ∀ i, b≤i → c.2 (.negSucc i)=false

theorem Bound.stepBound (h : Bound c b) (g : step machine c=some d) :
    Bound d (b+1) := by
  obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro i hi
  cases dir
  · change (if Int.negSucc i+(-1)=0 then bit else c.2 (Int.negSucc i+(-1)))=false
    rw [show Int.negSucc i+(-1)=Int.negSucc (i+1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)
  · change (if Int.negSucc i+1=0 then bit else c.2 (Int.negSucc i+1))=false
    rw [show Int.negSucc i+1=Int.negSucc (i-1) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)

theorem Bound.support (h : Bound c b) (g : run machine c t=some d) :
    Bound d (b+t) := by
  induction t generalizing d with
  | zero =>
    change some c=some d at g
    cases g
    exact h
  | succ t ih =>
    change (run machine c t).bind (step machine)=some d at g
    cases e : run machine c t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e] at g
      exact (ih e).stepBound g

theorem boundedOrbit {a u : ℕ} (lt : a<u) (eq : run machine c a=run machine c u)
    (j : ℕ) : ∃ i, i<u ∧ run machine c j=run machine c i := by
  induction j using Nat.strong_induction_on with
  | ind j ih =>
    by_cases small : j<u
    · exact ⟨j,small,rfl⟩
    obtain ⟨i,hi,r⟩ := ih (a+(j-u)) (by omega)
    refine ⟨i,hi,?_⟩
    rw [run_add,eq,←run_add,show u+(j-u)=j by omega] at r
    exact r


def East (c : Config 17) (b : ℕ) : Prop := ∀ i : ℕ, b<i → c.2 (i:ℤ)=false

theorem East.next (h : East c b) (g : step machine c=some d) : East d (b+1) := by
  obtain ⟨⟨bit,dir,s⟩,_,rfl⟩ := Option.map_eq_some_iff.mp g
  intro i hi
  cases dir
  · change (if (i:ℤ)+(-1)=0 then bit else c.2 ((i:ℤ)+(-1)))=false
    rw [show (i:ℤ)+(-1)=((i-1:ℕ):ℤ) by omega,ite_eq_right (by omega)]
    exact h _ (by omega)
  · change (if (i:ℤ)+1=0 then bit else c.2 ((i:ℤ)+1))=false
    rw [ite_eq_right (by omega)]
    exact h (i+1) (by omega)

theorem East.support (h : East c b) (g : run machine c t=some d) :
    East d (b+t) := by
  induction t generalizing d with
  | zero =>
    change some c=some d at g
    cases g
    exact h
  | succ t ih =>
    change (run machine c t).bind (step machine)=some d at g
    cases e : run machine c t with
    | none => rw [e] at g;contradiction
    | some z =>
      rw [e] at g
      exact (ih e).next g

theorem startWest (s : Bool) : Bound (initial s) 7 := by
  intro i hi
  cases s <;> simp [initial] <;> omega

theorem startEast (s : Bool) : East (initial s) 0 := by
  intro i hi
  cases s <;> simp [initial]

theorem westMark (hn : 6≤n) :
    (view (lane n [])).2 (.negSucc (n-3))=true := by
  change (one (n-3-1) (false::true::false::false::false::false::[]))[n-3]?.getD false=true
  apply (read_rep _ _ _ _).mpr
  refine .inr ⟨by omega,?_⟩
  rw [show n-3-(n-3-1)=1 by omega]
  rfl

theorem eastMark (n : ℕ) : (view (endFrame n [])).2 (↑(n+5:ℕ))=true := by
  change (one (n+4) [false,false])[n+3]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)

def repeats (c : Config 17) (a u : ℕ) : Prop :=
  a<u ∧ run machine c a=run machine c u

def Loop (c : Config 17) : Prop := ∃ a u, repeats c a u

theorem noRepeat (s : Bool) (all : ∀ k, Has (rowAt s k)) : ¬ Loop (initial s) := by
  rintro ⟨a,u,lt,eq⟩
  obtain ⟨t,_,path⟩ := stage s (k:=u+10) (fun j _ => all j)
  obtain ⟨i,hi,r⟩ := boundedOrbit lt eq t
  rw [r] at path
  have big : 7+i≤rowAt s (u+10)-3 := by unfold rowAt;omega
  have mark := westMark (n:=rowAt s (u+10)) (by omega)
  rw [(startWest s).support path _ big] at mark
  contradiction

theorem outputBound (s : Bool) {a u : ℕ} (rep : repeats (initial s) a u)
    (path : run machine (initial s) t=some (view (endFrame n []))) : n+6≤u := by
  obtain ⟨i,hi,r⟩ := boundedOrbit rep.1 rep.2 t
  rw [r] at path
  by_contra! tooLate
  have mark := eastMark n
  rw [(startEast s).support path (n+5) (by omega)] at mark
  contradiction

end TM17.Orbit17
#print axioms TM17.Orbit17.noRepeat
#print axioms TM17.Orbit17.outputBound
