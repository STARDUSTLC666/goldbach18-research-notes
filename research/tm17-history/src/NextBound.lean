import NextSeed
/-! Adapted from R83 LadderGrowth. Repetition bounds both sides of every
future tape. An exhausted row has a visible rightmost one. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Next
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

theorem startWest (s : Track) : Bound s.init s.west := s.leftBlank

theorem startEast (s : Track) : East s.init 0 := s.rightBlank

theorem westMark (hn : 6≤n) :
    (view (lane n [])).2 (.negSucc (n-4))=true := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+6 := ⟨n-6,by omega⟩
  change (one (k+1) [false,true,false,false])[k+2]?.getD false=true
  apply (read_rep _ _ _ _).mpr
  exact .inr ⟨by omega,by rw [show k+2-(k+1)=1 by omega];rfl⟩

theorem eastMark (n : ℕ) (pos : 1≤n) :
    (view (endFrame n [])).2 (↑(n+1:ℕ))=true := by
  obtain ⟨k,rfl⟩ : ∃ k,n=k+1 := ⟨n-1,by omega⟩
  change (one (k+1) [false,false])[k]?.getD false=true
  exact (read_rep _ _ _ _).mpr (.inl ⟨by omega,rfl⟩)

def repeats (c : Config 17) (a u : ℕ) : Prop :=
  a<u ∧ run machine c a=run machine c u

def Loop (c : Config 17) : Prop := ∃ a u, repeats c a u

theorem noRepeat (s : Track) (all : ∀ k, Has (rowAt s k)) : ¬ Loop s.init := by
  rintro ⟨a,u,lt,eq⟩
  obtain ⟨t,_,path⟩ := stage s (k:=u+s.west+10) (fun j _ => all j)
  obtain ⟨i,hi,r⟩ := boundedOrbit lt eq t
  rw [r] at path
  have big : s.west+i≤rowAt s (u+s.west+10)-4 := by unfold rowAt;omega
  have mark := westMark (n:=rowAt s (u+s.west+10)) (by unfold rowAt;omega)
  rw [(startWest s).support path _ big] at mark
  contradiction

theorem outputBound (s : Track) (pos : 1≤n) {a u : ℕ} (rep : repeats s.init a u)
    (path : run machine s.init t=some (view (endFrame n []))) : n+2≤u := by
  obtain ⟨i,hi,r⟩ := boundedOrbit rep.1 rep.2 t
  rw [r] at path
  by_contra! tooLate
  have mark := eastMark n pos
  rw [(startEast s).support path (n+1) (by omega)] at mark
  contradiction

end TM17.Next
#print axioms TM17.Next.noRepeat
#print axioms TM17.Next.outputBound
