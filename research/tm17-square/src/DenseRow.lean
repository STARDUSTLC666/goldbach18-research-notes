import DenseCore
/-!
The sum can be even or odd. Two pairs of adjacent marks, separated
by a variable gap, provide the entire input. A right hand zero at C
puts one more mark on the tape, which prepares the initial candidate.
-/

set_option autoImplicit false
set_option maxHeartbeats 1800000
namespace TM17.Dense

def seed (n : ℕ) : Config 16 :=
  (2,fun i : ℤ => decide (i= -(n:ℤ) ∨ i=1-(n:ℤ) ∨ i=1 ∨ i=2))

def Has (n : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=n
def Least (n a b : ℕ) : Prop :=
  a.Prime ∧ b.Prime ∧ a+b=n ∧ ∀ c d : ℕ, c.Prime → d.Prime → c+d=n → b≤d

def time (n : ℕ) := 1 + Split.lineTime (n-2) 2

def Ends (M : Machine 16) (x : Config 16) (t : ℕ) (y : Config 16) : Prop :=
  run M x t=some y ∧ step M y=none

def Halts (M : Machine 16) (x : Config 16) := ∃ t y, Ends M x t y
def Repeats (M : Machine 16) (x : Config 16) :=
  ∃ i j y, i<j ∧ run M x i=some y ∧ run M x j=some y

variable {M : Machine 16} {n i j t u a b : ℕ} {x y z : Config 16}

theorem Ends.later (f : Ends M x t y) (lt : t<u) : run M x u=none := by
  rw [show u=t+1+(u-t-1) by omega,run_add,run_add,f.1]
  change (step M y).bind _=_
  rw [f.2]
  rfl

theorem Ends.unique (f : Ends M x t y) (g : Ends M x u z) : t=u ∧ y=z := by
  rcases lt_trichotomy t u with lt|eq|gt
  · have h := f.later lt
    rw [g.1] at h
    contradiction
  · subst u
    exact ⟨rfl,Option.some.inj (f.1.symm.trans g.1)⟩
  · have h := g.later gt
    rw [f.1] at h
    contradiction

theorem exclusive (f : Halts M x) : ¬Repeats M x := by
  obtain ⟨t,y,e⟩ := f
  rintro ⟨i,j,z,lt,first,last⟩
  have le : i≤t := by
    by_contra! h
    rw [e.later h] at first
    contradiction
  have bad := e.later (show t<j+(t-i) by omega)
  have ok := e.1
  rw [show t=i+(t-i) by omega,run_add,first] at ok
  rw [run_add,last,ok] at bad
  contradiction

theorem start (o : Hole) (lo : 3≤n) :
    run (table o) (seed n) 1=some (input (n-2) 2) := by
  have r : (seed n).2 0=false := by apply decide_eq_false;omega
  change step (table o) (seed n)=_
  unfold step
  rw [r]
  change some ((1:Fin 16),fun i : ℤ =>
    if i+(-1)=0 then true else (seed n).2 (i+(-1)))=_
  apply congrArg some
  refine Prod.ext rfl ?_
  funext k
  change (if k+(-1)=0 then true else (seed n).2 (k+(-1)))=(Split.pair' (n-2) 2).2 k
  simp only [seed,Split.pair']
  split
  · symm;apply decide_eq_true;omega
  rw [decide_eq_decide]
  omega

theorem alternative (o : Hole) (lo : 3≤n) :
    (∃ a b, Least n a b ∧ run (table o) (seed n) (time n)=some (output a b)) ∨
    (¬Has n ∧ run (table o) (seed n) (time n)=some (edge n)) := by
  unfold time
  rw [run_add,start o lo,Option.bind_some]
  have sum : n-2+2=n := by omega
  rcases Split.lineAlternative none (show 1≤n-2 by omega) (le_refl 2) with
    ⟨a,b,⟨⟨ha,hb,s,_⟩,least⟩,h⟩ | ⟨absent,r⟩
  · refine .inl ⟨a,b,⟨ha,hb,s.trans sum,?_⟩,path o h.path⟩
    exact fun c d hc hd e => least c d ⟨hc,hd,e.trans sum.symm,hd.two_le⟩
  · have h := path o r.path
    rw [sum] at h
    refine .inr ⟨?_,h⟩
    rintro ⟨c,d,hc,hd,e⟩
    exact absent ⟨c,d,hc,hd,e.trans sum.symm,hd.two_le⟩

theorem win (o : Hole) (lo : 3≤n) (h : Has n) :
    ∃ a b, Least n a b ∧ run (table o) (seed n) (time n)=some (output a b) :=
  (alternative o lo).resolve_right (fun g => g.1 h)

theorem fail (o : Hole) (lo : 3≤n) (h : ¬Has n) :
    run (table o) (seed n) (time n)=some (edge n) :=
  ((alternative o lo).resolve_left (by
    rintro ⟨a,b,⟨ha,hb,s,_⟩,_⟩
    exact h ⟨a,b,ha,hb,s⟩)).2

theorem repeats (o : Hole) (lo : 3≤n) (h : ¬Has n) : Repeats (table o) (seed n) := by
  have f := fail o lo h
  refine ⟨time n,time n+2,_,by omega,f,?_⟩
  rw [run_add,f]
  exact cycle o n (by omega)

theorem Least.unique {c d : ℕ} (f : Least n a b) (g : Least n c d) :
    a=c ∧ b=d := by
  obtain ⟨ha,hb,s,u⟩ := f
  obtain ⟨hc,hd,r,v⟩ := g
  specialize u c d hc hd r
  specialize v a b ha hb s
  omega

theorem endsIff (lo : 3≤n) (t : ℕ) (y : Config 16) :
    Ends (table none) (seed n) t y ↔
      t=time n ∧ ∃ a b, Least n a b ∧ y=output a b := by
  constructor
  · intro e
    have h : Has n := by
      by_contra g
      exact exclusive ⟨t,y,e⟩ (repeats none lo g)
    obtain ⟨a,b,w,f⟩ := win none lo h
    obtain ⟨te,ye⟩ := e.unique ⟨f,stop a b⟩
    exact ⟨te,a,b,w,ye⟩
  · rintro ⟨rfl,a,b,w,rfl⟩
    obtain ⟨c,d,v,f⟩ := win none lo ⟨a,b,w.1,w.2.1,w.2.2.1⟩
    obtain ⟨rfl,rfl⟩ := w.unique v
    exact ⟨f,stop _ _⟩

theorem haltsIff (lo : 3≤n) : Halts (table none) (seed n) ↔ Has n := by
  constructor
  · rintro ⟨t,y,e⟩
    obtain ⟨_,a,b,⟨ha,hb,s,_⟩,_⟩ := (endsIff lo t y).mp e
    exact ⟨a,b,ha,hb,s⟩
  · intro h
    obtain ⟨a,b,_,f⟩ := win none lo h
    exact ⟨_,_,f,stop a b⟩

theorem repeatsIff (lo : 3≤n) : Repeats (table none) (seed n) ↔ ¬Has n :=
  ⟨fun f h => exclusive ((haltsIff lo).mpr h) f, repeats none lo⟩

end TM17.Dense
#print axioms TM17.Dense.start
#print axioms TM17.Dense.alternative
#print axioms TM17.Dense.endsIff
#print axioms TM17.Dense.haltsIff
#print axioms TM17.Dense.repeatsIff
