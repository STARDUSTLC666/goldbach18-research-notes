import ThreeRow
/-! Any finite input queue can be consumed by the same machine.
A first failed target is left in unary to the right of the head, with
the verified pairs for earlier targets still on the left. -/
set_option autoImplicit false
set_option maxHeartbeats 2900000
namespace TM17.Three
variable {n t u : ℕ} {xs ys : List ℕ}

def feed : List ℕ → Bits → Bits
  | [],r => r
  | n::xs,r => frame n (feed xs r)

def valid (xs : List ℕ) := ∀ n ∈ xs, 4≤n
def clean (xs : List ℕ) := ∀ n ∈ xs, Has n

inductive Ledger : List ℕ → Bits → Bits → Prop where
  | nil (l : Bits) : Ledger [] l l
  | cons {n a b : ℕ} {xs : List ℕ} {l h : Bits}
      (ok : Maximal n a b) (rest : Ledger xs (certificate a b l) h) :
      Ledger (n::xs) l h

theorem feedJoin (xs ys : List ℕ) (r : Bits) :
    feed (xs++ys) r=feed xs (feed ys r) := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append,feed,ih]

theorem passes (v : valid xs) (yes : clean xs) (l : Bits) :
    ∃ t h, xs.sum+10*xs.length≤t ∧ Ledger xs l h ∧
      ∀ r, Go table t (start l (feed xs r)) (start h r) := by
  induction xs generalizing l with
  | nil => exact ⟨0,l,le_rfl,.nil l,fun _ => Go.refl _ _⟩
  | cons n xs ih =>
    obtain ⟨a,b,i,m,le,g⟩ := rowYes (v n (by simp)) (yes n (by simp))
    obtain ⟨j,h,big,hist,k⟩ := ih
      (fun n hn => v n (List.mem_cons_of_mem _ hn))
      (fun n hn => yes n (List.mem_cons_of_mem _ hn)) (certificate a b l)
    exact ⟨i+j,h,by rw [List.sum_cons,List.length_cons];omega,.cons m hist,
      fun r => (g l _).plus (k r)⟩

theorem earliest (no : ¬clean xs) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬Has n := by
  induction xs with
  | nil => exact False.elim (no (by simp [clean]))
  | cons n xs ih =>
    by_cases ok : Has n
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

theorem rejected (v : valid xs) (yes : clean xs) (hn : 4≤n) (no : ¬Has n) (l : Bits) :
    ∃ t h, xs.sum+10*xs.length+n+11≤t ∧ Ledger xs l h ∧ ∀ r,
      Go table t (start l (feed xs (frame n r))) (terminal n h r) := by
  obtain ⟨i,h,lo,hist,g⟩ := passes v yes l
  obtain ⟨j,big,k⟩ := rowNo hn no
  exact ⟨i+j+1,h,by omega,hist,
    fun r => ((g _).plus (k _ r)).plus (stop (by omega : 1≤n) h r)⟩

theorem afterStop {x z : Config 16} (path : run table x t=some z)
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

theorem precise (v : valid xs) (yes : clean xs) (hn : 4≤n) (no : ¬Has n) (l : Bits) :
    ∃ t h, xs.sum+10*xs.length+n+11≤t ∧ Ledger xs l h ∧ ∀ r,
      run table (view (start l (feed xs (frame n r)))) t=some (view (terminal n h r)) ∧
      ∀ u, run table (view (start l (feed xs (frame n r)))) u=none ↔ t<u := by
  obtain ⟨i,h,le,m,g⟩ := rejected v yes hn no l
  exact ⟨i,h,le,m,fun r => ⟨iterate_sound (g r),fun _ =>
    afterStop (iterate_sound (g r)) (undefined n h r)⟩⟩

theorem drift (l : Bits) (t : ℕ) :
    Go table (t+4) (start l []) (R 1 (one t (false::false::true::l)) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    have st : Go table 1 (R 1 (one t (false::false::true::l)) [])
        (R 1 (one (t+1) (false::false::true::l)) []) := rfl
    exact ih.plus st

def input (xs : List ℕ) := view (start [] (feed xs []))

theorem safe (v : valid xs) (yes : clean xs) (t : ℕ) :
    run table (input xs) t≠none := by
  obtain ⟨i,h,_,_,g⟩ := passes v yes []
  have path := iterate_sound ((g []).plus (drift h t))
  intro bad
  unfold input at bad
  rw [show i+(t+4)=t+(i+4) by omega,run_add,bad] at path
  contradiction

theorem halted (v : valid xs) (bad : run table (input xs) t=none) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬Has n ∧ ys.sum+10*ys.length+n+12≤t := by
  have no : ¬clean xs := fun h => safe v h t bad
  obtain ⟨ys,n,zs,rfl,c,b⟩ := earliest no
  have vy : valid ys := fun k hk => v k (List.mem_append.mpr (Or.inl hk))
  have hn : 4≤n := v n (by simp)
  obtain ⟨i,_,le,_,g⟩ := precise vy c hn b []
  unfold input at bad
  rw [feedJoin,feed] at bad
  have lt := ((g _).2 t).mp bad
  exact ⟨ys,n,zs,rfl,c,b,by omega⟩

theorem finiteQueue (v : valid xs) :
    (∃ t, run table (input xs) t=none) ↔ ∃ n∈xs, ¬Has n := by
  constructor
  · rintro ⟨t,h⟩
    obtain ⟨ys,n,zs,rfl,_,b,_⟩ := halted v h
    exact ⟨n,by simp,b⟩
  rintro ⟨n,hn,bad⟩
  obtain ⟨ys,m,zs,rfl,c,b⟩ := earliest (xs:=xs) (fun h => bad (h n hn))
  have vy : valid ys := fun k hk => v k (List.mem_append.mpr (Or.inl hk))
  have hm : 4≤m := v m (by simp)
  obtain ⟨i,_,_,_,g⟩ := precise vy c hm b []
  refine ⟨i+1,?_⟩
  unfold input
  rw [feedJoin,feed]
  exact ((g _).2 _).mpr (by omega)

end TM17.Three
#print axioms TM17.Three.precise
#print axioms TM17.Three.halted
#print axioms TM17.Three.finiteQueue

