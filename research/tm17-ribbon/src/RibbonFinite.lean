import RibbonRows
/-! The first bad target halts at the seventh bit of the following row
header. A final header is always included, even on the empty queue. -/
set_option autoImplicit false
set_option maxHeartbeats 3600000
namespace TM17.Ribbon

def feed : List ℕ → Part
  | [] => id
  | n::xs => fun r => row n (feed xs r)

def valid (xs : List ℕ) := ∀ n∈xs, 4≤n
def clean (xs : List ℕ) := ∀ n∈xs, Has n
def stream (xs : List ℕ) := feed xs (openRow [])
def input (xs : List ℕ) := view (pre 2 [] (stream xs))

variable {xs ys : List ℕ} {n t u : ℕ} {s : Fin 14}
theorem append (xs ys : List ℕ) (r : Bits) :
    feed (xs++ys) r=feed xs (feed ys r) := by
  induction xs with
  | nil => rfl
  | cons n xs ih => simp only [List.cons_append,feed,ih]

theorem atLeast (h : 4≤n) : n≤(n-3)*n := by
  simpa only [one_mul] using Nat.mul_le_mul_right n (show 1≤n-3 by omega)

theorem passed (h : Green s) (v : valid xs) (yes : clean xs) :
    ∃ j, Green j ∧ Reads s (feed xs) j xs.sum := by
  induction xs generalizing s with
  | nil => exact ⟨s,h,fun l => ⟨0,l,le_rfl,fun _ => rfl⟩⟩
  | cons n xs ih =>
    have hn := v n (by simp)
    obtain ⟨j,g,e⟩ := fullRow h hn
    rcases e with ⟨b,_⟩|⟨_,a⟩
    · obtain ⟨k,c,f⟩ := ih b (fun m hm => v m (List.mem_cons_of_mem _ hm))
        (fun m hm => yes m (List.mem_cons_of_mem _ hm))
      exact ⟨k,c,g.thenDo f (by rw [List.sum_cons];exact Nat.add_le_add_right (atLeast hn) _)⟩
    exact (a (yes _ (by simp))).elim

theorem rejected (v : valid xs) (good : clean xs) (hn : 4≤n) (bad : ¬Has n) :
    Reads 2 (feed (xs++[n])) 9 (xs.sum+n) := by
  obtain ⟨j,h,g⟩ := passed (s:=2) (.inl rfl) v good
  obtain ⟨i,f,e⟩ := fullRow h hn
  rcases e with ⟨_,yes⟩|⟨rfl,_⟩
  · exact (bad yes).elim
  have p : feed (xs++[n])=(fun r => feed xs (row n r)) := by
    funext r
    exact append xs [n] _
  rw [p]
  exact g.thenDo f (Nat.add_le_add_left (atLeast hn) _)

theorem stop (l r : Bits) :
    run table (view (pre 9 l (openRow r))) 7=none := rfl

theorem blocked (v : valid xs) (good : clean xs) (hn : 4≤n) (bad : ¬Has n) :
    ∃ t, xs.sum+n+6≤t ∧ ∀ ys u, run table (input (xs++n::ys)) u=none ↔ t<u := by
  obtain ⟨i,l,le,g⟩ := rejected v good hn bad []
  refine ⟨i+6,by omega,?_⟩
  intro ys u
  obtain ⟨r,e⟩ : ∃ r, stream ys=openRow r := by
    cases ys with
    | nil => exact ⟨[],rfl⟩
    | cons k ys => exact ⟨scan (k-4) 2 (stream ys),rfl⟩
  have a : run table (input (xs++n::ys)) i=some (view (pre 9 l (openRow r))) := by
    unfold input stream
    rw [append]
    change run table (view (pre 2 [] (feed xs (row n (stream ys))))) i=_
    rw [e]
    have k := iterate_sound (g (openRow r))
    rwa [append] at k
  have live : run table (input (xs++n::ys)) (i+6)≠none := by
    rw [run_add,a,Option.bind_some]
    exact Option.some_ne_none _
  have dead : run table (input (xs++n::ys)) (i+7)=none := by
    rw [run_add,a];exact stop l r
  constructor
  · intro h
    by_contra! low
    apply live
    rw [show i+6=u+(i+6-u) by omega,run_add,h];rfl
  intro lt
  rw [show u=i+7+(u-(i+7)) by omega,run_add,dead];rfl

theorem drift (l : Bits) (t : ℕ) :
    Go table t (pre 13 l []) (R 13 (zero t (active l)) []) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    exact ih.plus (show Go table 1 (R 13 (zero t (active l)) [])
      (R 13 (zero (t+1) (active l)) []) from rfl)

theorem safe (v : valid xs) (yes : clean xs) (t : ℕ) :
    run table (input xs) t≠none := by
  obtain ⟨j,h,g⟩ := passed (s:=2) (.inl rfl) v yes
  have finish : Reads j openRow 13 0 := by
    rcases h with rfl|rfl
    · exact openRowC
    exact openRowD
  obtain ⟨i,l,_,e⟩ := g.thenDo finish (a:=0) (by omega) []
  have p : run table (input xs) (i+t)=some (view (R 13 (zero t (active l)) [])) :=
    iterate_sound ((e []).plus (drift l t))
  intro b
  rw [show i+t=t+i by omega,run_add,b] at p
  contradiction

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

theorem halted (v : valid xs) (bad : run table (input xs) t=none) :
    ∃ ys n zs, xs=ys++n::zs ∧ clean ys ∧ ¬Has n ∧ ys.sum+n+7≤t := by
  have no : ¬clean xs := fun h => safe v h t bad
  obtain ⟨ys,n,zs,rfl,c,b⟩ := earliest no
  have vy : valid ys := fun k hk => v k (List.mem_append.mpr (Or.inl hk))
  have hn : 4≤n := v n (by simp)
  obtain ⟨i,le,g⟩ := blocked vy c hn b
  have lt := (g zs t).mp bad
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
  obtain ⟨i,_,g⟩ := blocked vy c hm b
  refine ⟨i+6,?_⟩
  exact (g zs _).mpr (by omega)

end TM17.Ribbon
#print axioms TM17.Ribbon.blocked
#print axioms TM17.Ribbon.halted
#print axioms TM17.Ribbon.finiteQueue
