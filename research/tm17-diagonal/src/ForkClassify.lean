import ForkSolo
/-! Exact halting criterion for the two concrete tables on preloaded
even pairs. The pair computation and all boundary behavior are included. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
namespace TM17.Fork.Budget
variable {a : ℕ} {j : Labels a} {m : Machine a}
variable {p q n d k : ℕ} {x y : Config a}

def Periodic (m : Machine a) (x : Config a) :=
  ∃ y t s, 0<s ∧ run m x t=some y ∧ run m y s=some y

theorem Periodic.along {t : ℕ} (g : run m x t=some y) (h : Periodic m y) :
    Periodic m x := by
  obtain ⟨z,u,s,pos,a,b⟩ := h
  exact ⟨z,t+u,s,pos,by rw [run_add,g,Option.bind_some,a],b⟩

theorem Periodic.safe (h : Periodic m x) (t : ℕ) : ¬HaltAt m x t := by
  obtain ⟨z,u,s,pos,a,b⟩ := h
  have go (i : ℕ) : run m x (u+s*i)=some z := by
    induction i with
    | zero => simpa using a
    | succ i ih => rw [Nat.mul_succ,←Nat.add_assoc,run_add,ih,Option.bind_some,b]
  rintro ⟨y,e,halt⟩
  have past : run m x (t+1)=none := by rw [run_add,e];exact halt
  have g := go (t+1)
  have le := Nat.mul_le_mul_right (t+1) pos
  rw [show u+s*(t+1)=t+1+(u+s*(t+1)-(t+1)) by omega,run_add,past] at g
  contradiction

theorem noTriple (hn : 4≤n) (h : n.Prime) (g : (n+2).Prime) : ¬(n+4).Prime := by
  intro f
  have a := (Nat.prime_def_lt'.mp h).2 3 (by omega) (by omega)
  have b := (Nat.prime_def_lt'.mp g).2 3 (by omega) (by omega)
  have c := (Nat.prime_def_lt'.mp f).2 3 (by omega) (by omega)
  omega

theorem settle (w : Rules j m) (hn : 4≤n) (odd : n%2=1) (l r : Bits) :
    ∃ b, b≤2 ∧ ¬(n+2*b).Prime ∧
      Run m (solo j n l (zero 4 r)) (solo j (n+2*b) l (zero (4-2*b) r)) := by
  by_cases h : n.Prime
  · have first := grow w (by omega) odd h l (zero 2 r)
    by_cases g : (n+2).Prime
    · have second := grow w (by omega) (by omega) g l r
      exact ⟨2,le_rfl,noTriple hn h g,Run.ofGo (first.plus second)⟩
    exact ⟨1,by decide,g,Run.ofGo first⟩
  exact ⟨0,by decide,h,Run.refl _⟩

theorem badEnd (w : Rules j m) (lo : 5≤n) (odd : n%2=1) (bad : ¬n.Prime) (l : Bits) :
    Periodic m (view (pair j n 1 l [])) := by
  have start := boundary w lo odd bad l (zero 3 [])
  obtain ⟨b,_,composite,target⟩ := settle w (n:=n+2) (by omega) (by omega) l []
  obtain ⟨t,g⟩ := start.trans target
  have out := iterate_sound g
  rw [padded] at out
  have cyc := cycle w (by omega) composite l (zero (4-2*b) [])
  exact ⟨_,t,_,by unfold rewindCost;omega,out,iterate_sound cyc⟩

theorem badWalk (w : Rules j m) (u : Walk p q d k) (hp : 2≤p)
    (hn : 6≤p+q) (even : 2∣p+q) (bad : ¬(p+d).Prime) (l : Bits) :
    Periodic m (view (pair j p q l [])) := by
  have e := (u.account hn even).1
  obtain ⟨t,_,g⟩ := u.runToOne w hp
  exact Periodic.along (g l) (badEnd w (by omega) (by omega) bad l)

theorem iff17 (u : Walk p q d k) (hp : 2≤p) (hn : 6≤p+q)
    (even : 2∣p+q) (l : Bits) :
    (∃ t, HaltAt table17 (view (pair j17 p q l [])) t) ↔ (p+d).Prime := by
  constructor
  · rintro ⟨t,h⟩
    by_contra bad
    exact (badWalk rules17 u hp hn even bad l).safe t h
  intro h
  obtain ⟨t,_,g⟩ := stops17 u hp h
  exact ⟨t,g l⟩

theorem periodic16 (u : Walk p q d k) (hp : 2≤p) (hn : 6≤p+q)
    (even : 2∣p+q) (l : Bits) :
    Periodic table16 (view (pair j16 p q l [])) := by
  by_cases last : (p+d).Prime
  · obtain ⟨t,_,g⟩ := repeats16 u hp last
    obtain ⟨y,f⟩ := g l
    have e := f 0
    have h := f 1
    rw [show 2*1=2 by decide,run_add] at h
    simp only [Nat.mul_zero,Nat.add_zero] at e
    rw [e] at h
    exact ⟨y,t,2,by decide,e,h⟩
  exact badWalk rules16 u hp hn even last l

theorem classify (hp : 2≤p) (hq : 1≤q) (hn : 6≤p+q) (even : 2∣p+q) :
    ∃ d k, Walk p q d k ∧ d+1=q+2*k ∧ k≤q ∧ d<3*q ∧
      ∀ l : Bits, Periodic table16 (view (pair j16 p q l [])) ∧
      ((∃ t, HaltAt table17 (view (pair j17 p q l [])) t) ↔ (p+d).Prime) ∧
      (¬(p+d).Prime → Periodic table17 (view (pair j17 p q l []))) := by
  obtain ⟨d,k,u⟩ := existsWalk hp hq hn even
  obtain ⟨e,b,c,_⟩ := u.bound hn even
  exact ⟨d,k,u,e,b,c,fun l => ⟨periodic16 u hp hn even l,iff17 u hp hn even l,
    fun h => badWalk rules17 u hp hn even h l⟩⟩

end TM17.Fork.Budget
#print axioms TM17.Fork.Budget.Periodic.safe
#print axioms TM17.Fork.Budget.settle
#print axioms TM17.Fork.Budget.badEnd
#print axioms TM17.Fork.Budget.classify
