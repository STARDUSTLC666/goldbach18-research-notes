import LockEntry
/-! On a straight leftward sweep ending at Q, the tape determines
the past exactly, apart from the choice of the first control D or Q. -/
set_option autoImplicit false
set_option maxHeartbeats 5500000
namespace New18.Room.Fork41
open Motion
variable {x y z : FullConf} {n : ℕ}

def back (y : FullConf) (n : ℕ) (s : State) : FullConf :=
  (s,fun i => y.2 (i+n))

def west (x : FullConf) (n : ℕ) :=
  ∀ i : ℕ, i<n → dir (run fullStep x i)=false

def bar (y : FullConf) (n : ℕ) :=
  ∀ i : ℕ, 0 < i → i≤n → y.2 i=true

theorem toQ (h : (fullStep x).1=.Q) :
    (x.1=.D ∨ x.1=.Q) ∧ x.2 0=true ∧ dir x=false := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases a : t 0 <;> simp [fullStep,action,a,dir,Motion.code] at h ⊢

theorem fromD (h : (fullStep x).1=.D) (b : (fullStep x).2 1=true) :
    x.1=.K ∧ x.2 0=true ∧ dir x=true := by
  obtain ⟨s,t⟩ := x
  cases s <;> cases a : t 0 <;> simp [fullStep,action,a,dir,Motion.code] at h b ⊢

private theorem west_one (s : x.1=.D ∨ x.1=.Q) (v : x.2 0=true) :
    fullStep x = (.Q,fun i => x.2 (i-1)) := by
  rcases s with a|a <;> simp only [fullStep,a,v,action,Bool.false_eq_true,↓reduceIte]
  all_goals
    refine Prod.ext rfl ?_
    funext i
    change (if i+ -1 = 0 then true else x.2 (i+ -1)) = x.2 (i-1)
    rw [sub_eq_add_neg]
    split
    · next e => rw [e,v]
    rfl

theorem inverseQ (s : y.1=.Q) :
    fullStep x=y ↔ y.2 1=true ∧ (x=back y 1 .D ∨ x=back y 1 .Q) := by
  constructor
  · intro h
    obtain ⟨u,v,_⟩ := toQ (h.symm ▸ s : (fullStep x).1=.Q)
    subst y
    rw [west_one u v]
    have eq (r : State) (a : x.1=r) :
        x=back (.Q,fun i => x.2 (i-1)) 1 r := by
      refine Prod.ext a ?_
      funext i
      change x.2 i = x.2 (i+(1:ℕ)-1)
      simp
    exact ⟨by simpa using v,u.imp (eq .D) (eq .Q)⟩
  rintro ⟨v,rfl|rfl⟩
  · have k : (back y 1 .D).2 0=true := by simpa [back] using v
    rw [west_one (.inl rfl) k]
    refine Prod.ext s.symm ?_
    funext i
    simp [back]
  have k : (back y 1 .Q).2 0=true := by simpa [back] using v
  rw [west_one (.inr rfl) k]
  refine Prod.ext s.symm ?_
  funext i
  simp [back]

private lemma back_step (y : FullConf) (n : ℕ) (s : State) :
    back (back y 1 .Q) n s = back y (n+1) s := by
  refine Prod.ext rfl ?_
  funext i
  simp [back,add_assoc]

private lemma west_step (x : FullConf) (n : ℕ) :
    west x (n+1) ↔ west x n ∧ dir (run fullStep x n)=false := by
  constructor
  · exact fun h => ⟨fun i hi => h i (by omega),h n (by omega)⟩
  rintro ⟨a,b⟩ i hi
  by_cases e : i=n
  · rwa [e]
  exact a _ (by omega)

theorem reverse_sweep (s : y.1=.Q) (p : 0<n) (w : bar y n) :
    run fullStep x n=y ∧ west x n ↔ x=back y n .D ∨ x=back y n .Q := by
  induction n,p using Nat.le_induction generalizing y with
  | base =>
    have k : y.2 1=true := w 1 (by decide) le_rfl
    constructor
    · exact fun h => ((inverseQ s).mp h.1).2
    intro e
    have a := (inverseQ s).mpr ⟨k,e⟩
    refine ⟨a,?_⟩
    intro i hi
    rw [show i=0 by omega,run]
    exact (toQ (a.symm ▸ s)).2.2
  | succ n p ih =>
    have k : y.2 1=true := w 1 (by decide) (by omega)
    have c : bar (back y 1 .Q) n := by
      intro i ip il
      simp only [back]
      simpa using w (i+1) (by omega) (by omega)
    rw [←back_step y n .D,←back_step y n .Q,←ih rfl c,run,west_step]
    constructor
    · rintro ⟨g,a,b⟩
      rcases ((inverseQ s).mp g).2 with u|u
      · have t : (run fullStep x n).2 1=true := by
          rw [u]
          simpa [back] using w 2 (by decide) (by omega)
        have l : (run fullStep x n).1=.D := by rw [u];rfl
        obtain ⟨j,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (Nat.ne_of_gt p)
        have eq := (fromD (x:=run fullStep x j) l t).2.2
        exact False.elim (Bool.false_ne_true ((a j (by omega)).symm.trans eq))
      exact ⟨u,a⟩
    rintro ⟨u,a⟩
    have g := (inverseQ s).mpr (.intro k (.inr u))
    exact ⟨g,a,(toQ (g.symm ▸ s)).2.2⟩

end New18.Room.Fork41
#print axioms New18.Room.Fork41.inverseQ
#print axioms New18.Room.Fork41.reverse_sweep
