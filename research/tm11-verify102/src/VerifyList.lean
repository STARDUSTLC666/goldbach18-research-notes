import VerifyBase
/-! Exact times and output tape for arbitrary finite queues.
A terminal zero tail drifts to the right after the last prime. -/
set_option autoImplicit false
set_option maxHeartbeats 2200000
namespace TM17.Verify
open Split (mark Marker)
variable {n t u : ℕ} {xs : List ℕ}

def feed : List ℕ → Bits → Bits
  | [],r => r
  | n::ys,r => frame n (feed ys r)

def hist : List ℕ → Bits → Bits
  | [],l => l
  | n::ys,l => hist ys (frame n l)

def ticks : List ℕ → ℕ
  | [] => 0
  | n::ys => cost n + 1 + ticks ys

def valid (xs : List ℕ) := ∀ n ∈ xs, 2≤n
def clean (xs : List ℕ) := ∀ n ∈ xs, Nat.Prime n

def input (xs : List ℕ) := view (start [] (feed xs []))

theorem feedJoin (xs ys : List ℕ) (r : Bits) :
    feed (xs++ys) r=feed xs (feed ys r) := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append,feed,ih]

theorem ticksLength (xs : List ℕ) : xs.sum + 4*xs.length ≤ ticks xs := by
  induction xs with
  | nil => exact le_rfl
  | cons n xs ih =>
    rw [List.sum_cons,List.length_cons,ticks,cost]
    omega

theorem passes (yes : clean xs) (l r : Bits) :
    Go table (ticks xs) (start l (feed xs r)) (start (hist xs l) r) := by
  induction xs generalizing l with
  | nil => exact Go.refl _ _
  | cons n xs ih =>
    exact (accept (yes n (by simp)) l _).plus
      (ih (fun k hk => yes _ (List.mem_cons_of_mem _ hk)) (frame n l))

theorem earliest (no : ¬clean xs) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬n.Prime := by
  induction xs with
  | nil => exact False.elim (no (by simp [clean]))
  | cons n xs ih =>
    by_cases ok : n.Prime
    · have h : ¬clean xs := by
        intro all
        apply no
        intro k hk
        rcases List.mem_cons.mp hk with rfl|mem
        · exact ok
        exact all k mem
      obtain ⟨ys,m,zs,rfl,c,b⟩ := ih h
      refine ⟨n::ys,m,zs,rfl,?_,b⟩
      intro k hk
      rcases List.mem_cons.mp hk with rfl|mem
      · exact ok
      exact c _ mem
    exact ⟨[],n,xs,rfl,by simp [clean],ok⟩

theorem afterStop {x z : Config 11} (path : run table x t=some z)
    (dead : step table z=none) :
    run table x u=none ↔ t<u := by
  constructor
  · intro bad
    by_contra! low
    rw [show t=u+(t-u) by omega,run_add,bad] at path
    contradiction
  intro big
  have f : run table x (t+1)=none := by rw [run_add,path];exact dead
  rw [show u=t+1+(u-(t+1)) by omega,run_add,f]
  rfl

theorem precise (yes : clean xs) (hn : 2≤n) (no : ¬n.Prime) (l r : Bits) :
    run table (view (start l (feed xs (frame n r)))) (ticks xs+cost n)=
      some (view (gate n (mark n) (hist xs l) r)) ∧
    ∀ u, run table (view (start l (feed xs (frame n r)))) u=none ↔ ticks xs+cost n<u := by
  have path := iterate_sound ((passes yes l _).plus (check hn _ r))
  exact ⟨path,fun _ => afterStop path (reject hn no _ _)⟩

theorem drift (l : Bits) (t : ℕ) :
    Go table (t+4) (start l []) (R 2 (one t (false::false::true::l)) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have st : Go table 1 (R 2 (one t (false::false::true::l)) [])
        (R 2 (one (t+1) (false::false::true::l)) []) := rfl
    exact ih.plus st

theorem safe (yes : clean xs) (t : ℕ) :
    run table (input xs) t≠none := by
  have path := iterate_sound ((passes yes [] []).plus (drift _ t))
  intro bad
  unfold input at bad
  rw [show ticks xs+(t+4)=t+(ticks xs+4) by omega,run_add,bad] at path
  contradiction

theorem finiteQueue (v : valid xs) :
    (∃ t, run table (input xs) t=none) ↔ ∃ n∈xs, ¬n.Prime := by
  constructor
  · rintro ⟨t,b⟩
    have no : ¬clean xs := fun h => safe h t b
    obtain ⟨ys,n,zs,rfl,_,bad⟩ := earliest no
    exact ⟨n,by simp,bad⟩
  rintro ⟨n,hn,bad⟩
  obtain ⟨ys,m,zs,rfl,c,b⟩ := earliest (xs:=xs) (fun h => bad (h n hn))
  have hm : 2≤m := v m (by simp)
  refine ⟨ticks ys+cost m+1,?_⟩
  unfold input
  rw [feedJoin,feed]
  exact ((precise c hm b [] _).2 _).mpr (by omega)

end TM17.Verify
#print axioms TM17.Verify.passes
#print axioms TM17.Verify.precise
#print axioms TM17.Verify.finiteQueue
