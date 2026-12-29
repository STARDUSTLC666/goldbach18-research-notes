import BraidRow
/-! A finite observer stops just before O writes to the rightmost
cell. Ordinary O steps at internal seams are invisible to the observer.
Padding an exact-width computation gives a certified observed run. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Braid.Watch
abbrev T := Tape 17
abbrev M := table stopWord
def watch (x : T) := if x.s=14 ∧ x.right=[] then none else finiteStep M x
def walk (x : T) : ℕ → Option T
  | 0 => some x
  | t+1 => (walk x t).bind watch
def GoW (n : ℕ) (x y : T) := walk x n=some y
def Path (x y : T) := ∃ t, GoW t x y
def width (x : T) := x.left.length+x.right.length+1
def extra (x : T) : T := { x with right := x.right ++ [false] }

variable {x y z : T} {s t : ℕ}
theorem walk_add (x : T) (a b : ℕ) :
    walk x (a+b)=(walk x a).bind (fun y => walk y b) := by
  induction b with
  | zero => cases h : walk x a <;> rfl
  | succ b ih => rw [← Nat.add_assoc, walk, ih]; cases walk x a <;> rfl

theorem Path.trans (h : Path x y) (g : Path y z) : Path x z := by
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  refine ⟨a+b,?_⟩
  unfold GoW at *
  rw [walk_add,h]
  exact g

theorem Path.unique (h : Path x y) (g : Path x z) (hy : watch y=none)
    (hz : watch z=none) : y=z := by
  have one : ∀ {a b : ℕ} {v u : T}, GoW a x v → GoW b x u → watch v=none →
      a≤b → v=u := by
    intro a b v u hv hu stop le
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le le
    unfold GoW at *
    rw [walk_add,hv] at hu
    change walk v i=some u at hu
    cases i with
    | zero => exact Option.some.inj hu
    | succ i =>
      rw [Nat.add_comm,walk_add,walk,walk] at hu
      simp [stop] at hu
  obtain ⟨a,h⟩ := h
  obtain ⟨b,g⟩ := g
  rcases Nat.le_total a b with hab|hba
  · exact one h g hy hab
  · exact (one g h hz hba).symm

theorem original (h : GoW t x y) : Go M t x y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    change (walk x t).bind watch=some y at h
    cases e : walk x t with
    | none => rw [e] at h;contradiction
    | some u =>
      rw [e] at h
      change watch u=some y at h
      unfold watch at h
      split at h
      · contradiction
      · change (iterate M x t).bind (finiteStep M)=some y
        rw [show iterate M x t=some u from ih e]
        exact h

theorem motion (a : Move 17) :
    width x ≤ width (moveTape x a) ∧
    (width x=width (moveTape x a) → moveTape (extra x) a=extra (moveTape x a)) := by
  constructor
  · simp only [width,moveTape]
    split <;> simp <;> omega
  · intro h
    obtain ⟨q,l,b,r⟩ := x
    obtain ⟨v,d,u⟩ := a
    cases d
    · rfl
    · cases r with
      | nil => simp [width,moveTape] at h
      | cons t r => rfl

theorem advance (h : finiteStep M x=some y) :
    width x≤width y ∧ (width x=width y → watch (extra x)=some (extra y)) := by
  have free : (extra x).right≠[] := by simp [extra]
  rw [watch,ite_eq_right (fun e => free e.2)]
  change (act M x.s x.here).map (moveTape x)=some y at h
  change width x≤width y ∧ (width x=width y →
    (act M x.s x.here).map (moveTape (extra x))=some (extra y))
  cases e : act M x.s x.here with
  | none => rw [e] at h;contradiction
  | some a =>
    rw [e] at h
    have eq : moveTape x a=y := Option.some.inj h
    subst y
    exact ⟨(motion a).1,fun k => congrArg some ((motion a).2 k)⟩

theorem pad (h : Go M t x y) :
    width x≤width y ∧ (width x=width y → GoW t (extra x) (extra y)) := by
  induction t generalizing y with
  | zero =>
    have eq : x=y := Option.some.inj h
    subst y
    exact ⟨le_rfl,fun _ => rfl⟩
  | succ t ih =>
    change (iterate M x t).bind (finiteStep M)=some y at h
    cases e : iterate M x t with
    | none => rw [e] at h;contradiction
    | some u =>
      rw [e] at h
      obtain ⟨h1,g⟩ := ih e
      obtain ⟨h2,m⟩ := advance (x:=u) h
      refine ⟨by omega,fun hxy => ?_⟩
      unfold GoW at *
      rw [walk,g (by omega)]
      exact m (by omega)

theorem add (h : Go M t x y) (same : width x=width y) :
    Path (extra x) (extra y) := ⟨_,(pad h).2 same⟩

@[simp] theorem repLength (b : Bool) (n : ℕ) (l : Bits) :
    (rep b n l).length=n+l.length := by
  induction n with
  | zero => simp [rep]
  | succ n ih => rw [rep_succ,List.length_cons,ih];omega

@[simp] theorem repAppend (b : Bool) (n : ℕ) (l v : Bits) :
    rep b n l ++ v=rep b n (l++v) := by
  induction n with
  | zero => rfl
  | succ n ih => rw [rep_succ,List.cons_append,ih,rep_succ]
end TM17.Braid.Watch
#print axioms TM17.Braid.Watch.add
#print axioms TM17.Braid.Watch.original
