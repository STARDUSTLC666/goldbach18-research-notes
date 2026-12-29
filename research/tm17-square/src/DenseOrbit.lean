import DenseWindow
/-! A sixteen-state total table on the same three-mark stream.
Failure yields a two-step orbit at the time the 17-state version halts.
A repetition cannot coexist with arbitrarily long terminating sweeps. -/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Dense.Queue

def packed : Machine 16 :=
  let f := fun a : Move 16 => (!a.1,a.2)
  let m := Dense.table (some (false,true,9))
  fun s => ((m s).2.map f,(m s).1.map f)

def start16 : Config 16 := (0,tape.2)
def convert (x : Config 17) := project (flip x)
def obs (y : Config 16) := (y.1,y.2 0)

theorem total : ∀ s : Fin 16, ∀ b : Bool, act packed s b≠none := by decide

theorem rules (s : Fin 17) (b : Bool) (a : Move 17)
    (h : act machine s b=some a) :
    act packed (rename s) (!b)=some (!a.1,a.2.1,rename a.2.2) := by
  have g : ∀ (q : Fin 17) (c : Bool),
      act machine q c=none ∨
        (act machine q c).map (fun u => (!u.1,u.2.1,rename u.2.2)) =
           act packed (rename q) (!c) := by decide
  specialize g s b
  rw [h] at g
  exact (g.resolve_left (by simp)).symm

variable {x y : Config 17} {i j t : ℕ}

theorem next (h : step machine x=some y) : step packed (convert x)=some (convert y) := by
  change (act machine x.1 (x.2 0)).map _=some y at h
  cases e : act machine x.1 (x.2 0) with
  | none => rw [e] at h;contradiction
  | some a =>
    rw [e] at h
    rw [←Option.some.inj h]
    unfold step
    change (act packed (rename x.1) (!(x.2 0))).map _=_
    rw [rules _ _ _ e]
    apply congrArg some
    refine Prod.ext rfl ?_
    funext z
    dsimp only [convert,project,flip]
    by_cases d : z + (if a.2.1 then (1:ℤ) else -1)=0 <;>
      simp only [d,ite_true,ite_false]

theorem projectRun (h : run machine x t=some y) :
    run packed (convert x) t=some (convert y) := by
  induction t generalizing y with
  | zero => rw [←Option.some.inj h];rfl
  | succ t ih =>
    rw [run_add] at h ⊢
    cases g : run machine x t with
    | none => rw [g] at h;contradiction
    | some z =>
      rw [g] at h
      rw [ih g]
      exact next h

theorem incoming (h : step machine x=some y) (e : y.1=4) : y.2 1=false := by
  have all : ∀ (q : Fin 17) (c : Bool),
      ((act machine q c).map (fun a => a.2.2)) ≠ some 4 ∨
        act machine q c=some (false,false,4) := by decide
  change (act machine x.1 (x.2 0)).map _=some y at h
  rcases all x.1 (x.2 0) with other | edge
  · have same := congrArg (Option.map Prod.fst) h
    rw [Option.map_some,e] at same
    exact (other (by rw [←same];cases act machine x.1 (x.2 0) <;> rfl)).elim
  rw [edge] at h
  rw [←Option.some.inj h]
  rfl

theorem missing (h : step machine y=none) : y.1=4 ∧ y.2 0=true := by
  have only : ∀ (q : Fin 17) (c : Bool),
      act machine q c=none → q=4 ∧ c=true := by decide
  apply only
  change (act machine y.1 (y.2 0)).map _=none at h
  simpa using h

theorem two (e : y.1=4) (a : y.2 0=true) (b : y.2 1=false) :
    run packed (convert y) 2=some (convert y) ∧ step packed (convert y)≠some (convert y) := by
  let m : Config 16 := (1,fun i => if i+1=0 then false else !(y.2 (i+1)))
  have f : step packed (convert y)=some m := by
    unfold step convert project flip
    simp only [e,a]
    rfl
  have g : step packed m=some (convert y) := by
    have c : m.2 0=true := by change (!(y.2 1))=true;rw [b];rfl
    unfold step
    rw [c]
    change some ((12:Fin 16),fun i : ℤ =>
      if i+(-1)=0 then true else m.2 (i+(-1)))=_
    apply congrArg some
    refine Prod.ext (by change 12=rename y.1;rw [e];rfl) ?_
    funext i
    change (if i+(-1)=0 then true else m.2 (i+(-1)))=(!(y.2 i))
    dsimp only [m]
    rw [show i+(-1)+1=i by omega]
    split
    · rw [show i=1 by omega,b];rfl
    split
    · rw [show i=0 by omega,a];rfl
    rfl
  constructor
  · change (step packed (convert y)).bind (step packed)=_
    rw [f]
    exact g
  rw [f]
  intro eq
  have q : 1=rename y.1 := congrArg Prod.fst (Option.some.inj eq)
  rw [e] at q
  contradiction

theorem loopAt (h : EndAt machine stream t) :
    ∃ c, run packed start16 t=some c ∧
        run packed start16 (t+2)=some c ∧ step packed c≠some c := by
  obtain ⟨y,path,halt⟩ := h
  obtain ⟨e,a⟩ := missing halt
  have b : y.2 1=false := by
    cases t with
    | zero =>
      rw [←Option.some.inj path] at e
      contradiction
    | succ t =>
      rw [run_add] at path
      cases g : run machine stream t with
      | none => rw [g] at path;contradiction
      | some z =>
        rw [g] at path
        exact incoming (x:=z) path e
  have g : run packed start16 t=some (convert y) := projectRun path
  exact ⟨_,g,by rw [run_add,g];exact (two e a b).1,(two e a b).2⟩

theorem readC {b : Bool} (h : seen stream t=some (2,b)) :
    (run packed start16 t).map obs=some (2,!b) := by
  unfold seen at h
  cases f : run machine stream t with
  | none => rw [f] at h;contradiction
  | some z =>
    rw [f] at h
    have g : run packed start16 t=some (convert z) := projectRun f
    obtain ⟨s,c⟩ := Prod.mk.inj (show (z.1,z.2 0)=(2,b) from Option.some.inj h)
    rw [g]
    change some (rename z.1,!(z.2 0))=_
    rw [s,c]
    rfl

theorem noRepeat (all : ∀ n, 4≤n → n%2=0 → Has n) : ¬Repeats packed start16 := by
  rintro ⟨i,j,z,lt,f,g⟩
  have good : Good 4 j := fun d _ => all _ (by omega) (by omega)
  let u := 4+2*j-2
  let v := u-(j-i)
  have endC := readC (wide good (le_refl u))
  have prevC := readC (wide good (show v≤u by unfold v;omega))
  have le : j≤startSweep j := by unfold startSweep;have := lower 4 j;omega
  have eq : run packed start16 (startSweep j+v)=run packed start16 (startSweep j+u) := by
    let w := startSweep j+u-j
    rw [show startSweep j+v=i+w by unfold w v u;omega,
        show startSweep j+u=j+w by unfold w;omega,run_add,run_add,f,g]
  rw [eq,endC] at prevC
  rw [decide_eq_false (show ¬u<4+2*j-2 by unfold u;omega),
    decide_eq_true (show v<4+2*j-2 by unfold v u;omega)] at prevC
  contradiction

theorem cycleIff :
    Repeats packed start16 ↔ ∃ n, 4≤n ∧ n%2=0 ∧ ¬Has n := by
  constructor
  · intro repeated
    by_contra! no
    exact noRepeat no repeated
  · intro h
    obtain ⟨t,stop⟩ := haltIff.mpr h
    obtain ⟨c,f,g,_⟩ := loopAt stop
    exact ⟨t,t+2,c,by omega,f,g⟩

end TM17.Dense.Queue
#print axioms TM17.Dense.Queue.total
#print axioms TM17.Dense.Queue.projectRun
#print axioms TM17.Dense.Queue.loopAt
#print axioms TM17.Dense.Queue.noRepeat
#print axioms TM17.Dense.Queue.cycleIff
