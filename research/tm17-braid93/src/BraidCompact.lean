import BraidRow
/-! In this wiring the extra row Q and row B coincide. Merge them
for every run, including arbitrary input tapes and machine phases. -/
set_option autoImplicit false
set_option maxHeartbeats 4600000
namespace TM17.Braid.Compact
def squash (s : Fin 17) : Fin 16 :=
  if h : s.val<16 then ⟨s.val,h⟩ else 1

def move (u : Move 17) : Move 16 := (u.1,u.2.1,squash u.2.2)
def tape (x : Tape 17) : Tape 16 := ⟨squash x.s,x.left,x.here,x.right⟩
def project (x : Config 17) : Config 16 := (squash x.1,x.2)
def short : Machine 16 := fun s =>
  let r := table shortWord (Fin.castSucc s)
  (r.1.map move,r.2.map move)

theorem row : ∀ (s : Fin 17) (b : Bool),
    act short (squash s) b=(act (table shortWord) s b).map move := by decide +kernel

theorem stepEq (x : Config 17) :
    step short (project x) = (step (table shortWord) x).map project := by
  let f := fun (u : Move 16) => (u.2.2,fun i : ℤ =>
    let j := i+if u.2.1 then 1 else -1
    if j=0 then u.1 else x.2 j)
  change (act short (squash x.1) (x.2 0)).map f = _
  rw [row]
  unfold step
  change _ = ((act (table shortWord) x.1 (x.2 0)).map _).map project
  cases act (table shortWord) x.1 (x.2 0) with
  | none => rfl
  | some v => rcases v with ⟨a,b,c⟩;rfl

theorem runEq (x : Config 17) (t : ℕ) :
    run short (project x) t=(run (table shortWord) x t).map project := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run short (project x) t).bind (step short) =
      ((run (table shortWord) x t).bind (step (table shortWord))).map project
    rw [ih]
    cases run (table shortWord) x t with
    | none => rfl
    | some v => exact stepEq v

theorem lower {t : ℕ} {x y : Tape 17} (g : Go (table shortWord) t x y) :
    run short (view (tape x)) t=some (view (tape y)) := by
  change run short (project (view x)) t=some (project (view y))
  rw [runEq,iterate_sound g]
  rfl

variable {p q n : ℕ}
theorem fallback (hp : 2≤p) (hq : 2≤q) (bad : ¬(p.Prime ∧ q.Prime)) (l r : Bits) :
    reaches short (view (tape (pair p q l r))) (view (tape (pair (p-1) (q+1) l r))) := by
  obtain ⟨t,pos,g⟩ := reject shortWord hp hq bad l r
  exact ⟨t,pos,lower g⟩

theorem plant (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    reaches short (view (tape (pair p q l r))) (view (tape (tag p q l r))) :=
  ⟨_,by omega,lower (planted shortWord hp hq l r)⟩

theorem loop (q : ℕ) (l r : Bits) :
    run short (view (tape (drain q l r))) 2 = some (view (tape (drain q l r))) :=
  lower (show Go (table shortWord) 2 (drain q l r) (drain q l r) from rfl)

theorem boundary (q : ℕ) (l r : Bits) :
    run short (view (tape (pair 1 q l r))) 6 = some (view (tape (drain q l r))) :=
  lower (limit shortWord q l r)

theorem complete (hn : 4≤n) (l r : Bits) :
    (Has n ∧ ∃ a b t, First (n-2) 2 a b ∧
      run short (view (tape (pair (n-2) 2 l r))) t=some (view (tape (tag a b l r)))) ∨
    (¬Has n ∧ ∃ t, run short (view (tape (pair (n-2) 2 l r))) t =
      some (view (tape (drain (n-1) l r)))) := by
  rcases full hn l r with ⟨a,i,j,t,f,g⟩ | ⟨a,_,t,g⟩
  · exact Or.inl ⟨a,i,j,t+1,f,lower ((g shortWord).plus
      (show Go (table shortWord) 1 (front i j l r) (tag i j l r) from rfl))⟩
  · rw [show n-2+2-1=n-1 by omega] at g
    exact Or.inr ⟨a,t+6, lower ((g shortWord).plus (limit _ _ _ _))⟩

end TM17.Braid.Compact
#print axioms TM17.Braid.Compact.runEq
#print axioms TM17.Braid.Compact.fallback
#print axioms TM17.Braid.Compact.complete
