import TraceBound
/-! Fixed observation sequence. The first 207 entries use the shared
word. Only the later writes and directions are needed for sharpness.
Source of observations: #15484, comment 20861599. -/
set_option autoImplicit false
set_option maxRecDepth 16000
set_option maxHeartbeats 18000000
namespace TM17.Trace93
open Shortcut (haltAt)

def observation (t : ℕ) : Bool × Bool :=
  if t<207 then (writeBit (17+t),direction (17+t)) else
  let x := 1336747515992297402531588510344567354969472999690643938354029555178675791357647679253739153370671351371983787567691856876027729939140287117512966234838806523710849884069515674304768670277846072372980918871885418415403553840315106584193086949698771696295733981782102891787927079550358156072362435319748484910014447910017217455711403497785045605657672073978671180593811365815765281863459303248323720997999794107432630985935092392611962645848827322764545668333435620216588837103743630677299351599 >>> (2*(t-207))
  (x % 2 == 1,x/2 % 2 == 1)

def Matches {k : ℕ} (m : Machine k) (s : Fin k) (n : ℕ) :=
  ∀ i, i<n → ink m s i=some (observation i)

def segment {k : ℕ} (m : Machine k) : ℕ → ℕ → Tape k → Bool
  | 0,_,_ => true
  | n+1,t,x =>
    match act m x.s x.here with
    | none => false
    | some u =>
      ((u.1,u.2.1)==observation t) && segment m n (t+1) (moveTape x u)

theorem valid {k : ℕ} {m : Machine k} {x : Tape k} {n t : ℕ}
    (h : segment m n t x=true) (i : ℕ) (hi : i<n) :
    (run m (view x) i).bind (fun c =>
      (act m c.1 (c.2 0)).map fun u => (u.1,u.2.1))=some (observation (t+i)) := by
  induction n generalizing x t i with
  | zero => omega
  | succ n ih =>
    rw [segment] at h
    cases a : act m x.s x.here with
    | none => rw [a] at h;contradiction
    | some u =>
      rw [a] at h
      dsimp only at h
      rw [Bool.and_eq_true,beq_iff_eq] at h
      cases i with
      | zero =>
        change (act m x.s x.here).map _=_
        rw [a,Option.map_some,h.1,Nat.add_zero]
      | succ i =>
        have go : Go m 1 x (moveTape x u) := by
          change (act m x.s x.here).map (moveTape x)=_
          rw [a];rfl
        rw [show i+1=1+i by omega,run_add,iterate_sound go,Option.bind_some,
          show t+(1+i)=t+1+i by omega]
        exact ih h.2 _ (by omega)

theorem fromSegment {k : ℕ} {m : Machine k} {s : Fin k} {n : ℕ}
    (h : segment m n 0 (vacant s)=true) : Matches m s n := by
  intro i l
  have g := valid h i l
  rw [view_vacant,Nat.zero_add] at g
  exact g

theorem stopWord : Matches stop 4 1024 := fromSegment (by decide +kernel)
theorem silentWord : Matches silent 4 1025 := fromSegment (by decide +kernel)

variable {m : Machine 17} {s : Fin 17} {n : ℕ}

theorem beginsOf (h : Matches m s n) (l : 207≤n) : Begins m s := by
  intro i a
  have e := h i (by omega)
  rw [observation,ite_eq_left a] at e
  exact e

theorem haltInk {i : ℕ} (h : haltAt m (blank s) i) : ink m s i=none := by
  obtain ⟨x,e,z⟩ := h
  unfold ink
  rw [e,Option.bind_some]
  unfold step at z
  rw [show act m x.1 (x.2 0)=none from Option.map_eq_none_iff.mp z]
  rfl

theorem genuineMaximum (d : ℕ) :
    (∃ (m : Machine 17) (s : Fin 17), Matches m s d ∧ ∃ t, haltAt m (blank s) t)
      ↔ d≤1024 := by
  constructor
  · rintro ⟨a,v,h,t,g⟩
    by_contra! l
    obtain rfl := exactTime (beginsOf h (by omega)) g
    have f := h 1024 l
    rw [haltInk g] at f
    contradiction
  · intro l
    exact ⟨stop,4,fun i hi => stopWord i (by omega),1024,realStop⟩

end TM17.Trace93
#print axioms TM17.Trace93.silentWord
#print axioms TM17.Trace93.genuineMaximum
