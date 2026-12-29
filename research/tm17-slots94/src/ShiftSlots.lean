import ShiftCut
/-! First reads of all 34 slots from the standard pair and the two marks.
Each observation includes an offset separating the two possible
directions of motion, even in head-relative tape coordinates. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 10000
namespace TM17.Shift.Slots
open Cut

def beginTape (flag : Bool) := if flag then init else point 3 3 [] []
def source (flag : Bool) := if flag then two else seed []
def last (flag : Bool) := if flag then 11880366 else 11880264
def first33 (flag : Bool) := if flag then 921 else 135
theorem start (flag : Bool) : view (beginTape flag)=source flag := by
  cases flag
  · rfl
  · exact initial

def Reading (x : Config 17) (s : Fin 17) (b : Bool) (t : ℕ) :=
  ∃ c, run table x t=some c ∧ c.1=s ∧ c.2 0=b

def First (x : Config 17) (s : Fin 17) (b : Bool) (t : ℕ) (j : ℤ) :=
  (∀ i<t, ¬ Reading x s b i) ∧
  ∃ c, run table x t=some c ∧ c.1=s ∧ c.2 0=b ∧
    j+1≠0 ∧ j+(-1)≠0 ∧ c.2 (j+1)≠c.2 (j+(-1))

private theorem kept (x : Config 17) (a : Move 17)
    (h : act silent x.1 (x.2 0)=some a) : act table x.1 (x.2 0)=some a := by
  unfold act silent at *
  split at h <;> split at h <;> simp_all

private theorem agree {x y : Config 17} {t : ℕ}
    (h : run silent x t=some y) : run table x t=some y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    change (run silent x t).bind (step silent)=some y at h
    cases e : run silent x t with
    | none => rw [e] at h; contradiction
    | some z =>
      rw [e] at h
      change step silent z=some y at h
      change (run table x t).bind (step table)=some y
      rw [ih e]
      change step table z=some y
      unfold step at *
      change (act silent z.1 (z.2 0)).map _=some y at h
      change (act table z.1 (z.2 0)).map _=some y
      cases f : act silent z.1 (z.2 0) with
      | none => rw [f] at h; contradiction
      | some a => rw [kept z a f];rw [f] at h;exact h

theorem finish (flag : Bool) : run silent (source flag) (last flag)=some (view stop) := by
  cases flag
  · exact onSeed
  · exact onTwo

theorem same (flag : Bool) (t : ℕ) (le : t≤last flag) :
    run silent (source flag) t=run table (source flag) t := by
  have h := finish flag
  rw [←Nat.add_sub_of_le le, run_add] at h
  cases e : run silent (source flag) t with
  | none => rw [e] at h; contradiction
  | some y => exact (agree e).symm

theorem firstE (flag : Bool) : First (source flag) 4 false (last flag) 2 := by
  constructor
  · rintro i hi ⟨x,h,a,b⟩
    have step0 : step silent x=none := by simp [step,a,b,silent]
    have g := finish flag
    rw [←Nat.add_sub_of_le hi,run_add,run_add silent _ i 1,same flag i (by omega),h] at g
    simp [run,step0] at g
  · exact ⟨view stop,agree (finish flag),rfl,rfl,by decide,by decide,by decide +kernel⟩

def sample0 : Fin 17 → Bool → ℕ × ℤ
  | 0 => fun b => if b then (7, 4) else (6, 5)
  | 1 => fun b => if b then (19, 2) else (0, 3)
  | 2 => fun b => if b then (71, 3) else (31, 2)
  | 3 => fun b => if b then (107, 3) else (30, 3)
  | 4 => fun b => if b then (114, 2) else (11880264, 2)
  | 5 => fun b => if b then (17, 2) else (82, 4)
  | 6 => fun b => if b then (3, 4) else (2, 3)
  | 7 => fun b => if b then (23, 2) else (4, 5)
  | 8 => fun b => if b then (5, 6) else (14, 2)
  | 9 => fun b => if b then (116, 6) else (32, 3)
  | 10 => fun b => if b then (29, 2) else (8, 3)
  | 11 => fun b => if b then (16, 3) else (15, 2)
  | 12 => fun b => if b then (18, 3) else (1, 2)
  | 13 => fun b => if b then (9, 2) else (135, 4)
  | 14 => fun b => if b then (113, 7) else (108, 2)
  | 15 => fun b => if b then (33, 2) else (69, -3)
  | _ => fun b => if b then (119, 3) else (72, 2)

def sample1 : Fin 17 → Bool → ℕ × ℤ
  | 0 => fun b => if b then (39, 7) else (38, 2)
  | 1 => fun b => if b then (87, 3) else (26, 2)
  | 2 => fun b => if b then (16, 8) else (13, 11)
  | 3 => fun b => if b then (376, 4) else (882, 3)
  | 4 => fun b => if b then (12, 2) else (11880366, 2)
  | 5 => fun b => if b then (67, 3) else (61, 5)
  | 6 => fun b => if b then (35, 7) else (28, 4)
  | 7 => fun b => if b then (75, 2) else (36, 2)
  | 8 => fun b => if b then (37, 3) else (58, 3)
  | 9 => fun b => if b then (14, 10) else (884, 3)
  | 10 => fun b => if b then (375, 2) else (40, 6)
  | 11 => fun b => if b then (60, 6) else (59, 2)
  | 12 => fun b => if b then (259, 4) else (27, 3)
  | 13 => fun b => if b then (47, 3) else (41, 5)
  | 14 => fun b => if b then (11, 11) else (0, -10)
  | 15 => fun b => if b then (885, 2) else (921, -3)
  | _ => fun b => if b then (17, 7) else (25, -9)

def sample (flag : Bool) := if flag then sample1 else sample0

private def check (s : Fin 17) (b : Bool) (j : ℤ) : ℕ → Tape 17 → Bool
  | 0,x => decide (x.s=s ∧ x.here=b ∧ j+1≠0 ∧ j+(-1)≠0 ∧
      (view x).2 (j+1)≠(view x).2 (j+(-1)))
  | t+1,x =>
    if x.s=s ∧ x.here=b then false else
    match finiteStep table x with
    | none => false
    | some y => check s b j t y

private theorem sound {s : Fin 17} {b : Bool} {j : ℤ} {t : ℕ} {x : Tape 17}
    (h : check s b j t x=true) : First (view x) s b t j := by
  induction t generalizing x with
  | zero =>
    rw [check,decide_eq_true_eq] at h
    exact ⟨by intros;omega,view x,rfl,h⟩
  | succ t ih =>
    rw [check] at h
    split at h
    · contradiction
    rename_i bad
    cases e : finiteStep table x with
    | none => rw [e] at h;contradiction
    | some y =>
      rw [e] at h
      obtain ⟨before,z,hz,obs⟩ := ih (x:=y) h
      have g := iterate_sound (M:=table) (x:=x) (y:=y) (n:=1) e
      have adds (u : ℕ) : run table (view x) (u+1)=run table (view y) u := by
        rw [Nat.add_comm,run_add,g];rfl
      refine ⟨?_,z,(adds t).trans hz,obs⟩
      rintro (_|i) lt ⟨v,hv,a,b⟩
      · have eq : view x=v := Option.some.inj hv
        subst v
        exact bad ⟨a,b⟩
      · exact before i (by omega) ⟨v,(adds i).symm.trans hv,a,b⟩

private def certified (f : Bool) (s : Fin 17) (b : Bool) :=
  let a := sample f s b
  if s=4 ∧ b=false then true else
  decide (a.1≤first33 f) && check s b a.2 a.1 (beginTape f)

set_option maxHeartbeats 27000000 in
private theorem record : ∀ f s b, certified f s b=true := by decide +kernel

theorem earliest (f : Bool) (s : Fin 17) (b : Bool) :
    First (source f) s b (sample f s b).1 (sample f s b).2 ∧
      (sample f s b).1≤last f := by
  by_cases ex : s=4 ∧ b=false
  · obtain ⟨rfl,rfl⟩ := ex
    cases f
    · exact ⟨firstE false,le_rfl⟩
    · exact ⟨firstE true,le_rfl⟩
  have g := record f s b
  unfold certified at g
  dsimp only at g
  rw [ite_eq_right ex,Bool.and_eq_true,decide_eq_true_eq] at g
  rw [←start]
  exact ⟨sound g.2, g.1.trans (by cases f <;> decide)⟩
end TM17.Shift.Slots
#print axioms TM17.Shift.Slots.earliest
