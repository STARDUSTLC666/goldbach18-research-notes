import Frame106
/-! Every possible start state on a blank tape. Beyond seven steps
there is a ray, or a recurrence of the head-relative configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 120000000
set_option maxRecDepth 70000
namespace Pair106
open ZeroStart Infer105
def sameBits (l r : Bits) :=
  (List.range (max l.length r.length)).all fun i => l.getD i false == r.getD i false
theorem sameAt {l r : Bits} (h : sameBits l r=true) (i : ℕ) :
    l.getD i false=r.getD i false := by
  by_cases a : i < max l.length r.length
  · exact beq_iff_eq.mp (List.all_eq_true.mp h i (List.mem_range.mpr a))
  simp only [List.getD_eq_getElem?_getD,List.getElem?_eq_none (by omega : l.length ≤ i),
    List.getElem?_eq_none (by omega : r.length ≤ i)]
def sameView (x y : Zip) :=
  x.state==y.state && sameBits x.back y.back && sameBits x.fore y.fore
theorem sameFrame {x y : Zip} (h : sameView x y=true) : frame x=frame y := by
  simp only [sameView,Bool.and_eq_true,beq_iff_eq] at h
  refine Prod.ext h.1.1 (funext fun i => ?_)
  cases i with
  | ofNat j => exact sameAt h.2 j
  | negSucc j => exact sameAt h.1.2 j

def clean (d : Bool) (z : Zip) :=
  if d then sameBits z.fore [] else sameBits z.back [] && !front z.fore
theorem clear {d : Bool} {z : Zip} (h : clean d z=true) : clearSide d (frame z).2 := by
  intro i l
  cases d with
  | false =>
    simp only [clean,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.not_eq_true'] at h
    simp only [Bool.false_eq_true,ite_false] at l
    cases i with
    | ofNat j =>
      change (j : ℤ) ≤ 0 at l
      have e : j=0 := by omega
      subst j
      exact List.headD_eq_getD.symm.trans h.2
    | negSucc j =>
      change z.back.getD j false=false
      rw [sameAt h.1];simp
  | true =>
    simp only [clean,ite_true] at h
    simp only [ite_true] at l
    cases i with
    | negSucc j => omega
    | ofNat j =>
      change z.fore.getD j false=false
      rw [sameAt h];simp

def along (m : Table) (z : Zip) := match m z.state false with
  | none => false
  | some (_,d,q) => q==z.state && clean d z
theorem rayOK {m : Table} {z : Zip} (h : along m z=true) : Ray m (frame z) := by
  unfold along at h
  cases g : m z.state false with
  | none => simp [g] at h
  | some a =>
    obtain ⟨w,d,q⟩ := a
    simp only [g,Bool.and_eq_true,beq_iff_eq] at h
    rw [h.1] at g
    exact ⟨w,d,g,clear h.2⟩

def closing (m : Table) (z : Zip) :=
  along m z || match iter (tick m) z 42 with
    | none => false
    | some u => sameView u z

def check (m : Table) (s : Fin 16) :=
  match iter (tick m) (seed s) 7 with
  | none => false
  | some z => closing m z

theorem verified : ∀ a b r s, (a=true ∨ s≠13) → check (R106.candidate a b r) s=true := by
  decide +kernel

theorem periodic {m : Table} {x : Frame} (e : iter (step m) x 42=some x) (t : ℕ) :
    ¬Stops (step m) x t := by
  induction t using Nat.strongRecOn with
  | ind t ih =>
    intro halt
    obtain ⟨a,g⟩ := stop_split e halt
    exact ih (t-42) (by omega) g

theorem safe {m : Table} {s : Fin 16} (h : check m s=true) (t : ℕ) :
    ¬Stops (step m) (s,zero) t := by
  rw [←seedEq]
  unfold check at h
  cases g : iter (tick m) (seed s) 7 with
  | none => simp [g] at h
  | some z =>
    have p := runs (m:=m) (seed s) 7
    rw [g,Option.map_some] at p
    intro hit
    have k := (stop_split p hit).2
    simp only [g,closing,Bool.or_eq_true] at h
    rcases h with a|a
    · exact forever (rayOK a) _ k
    cases u : iter (tick m) z 42 with
    | none => simp [u] at a
    | some v =>
      rw [u] at a
      have r := runs (m:=m) z 42
      rw [u,Option.map_some,sameFrame a] at r
      exact periodic r _ k

theorem blank (a b r : Bool) (s : Fin 16) (t : ℕ) :
    Stops (step (R106.candidate a b r)) (s,zero) t ↔ (a=false ∧ s=13 ∧ t=0) := by
  by_cases h : a=true ∨ s≠13
  · refine ⟨fun g => (safe (verified _ _ _ _ h) t g).elim,?_⟩
    rintro ⟨rfl,rfl,_⟩;simp at h
  push Not at h
  obtain ⟨ne,rfl⟩ := h
  have eq := Bool.eq_false_iff.mpr ne
  subst a
  have no : ∀ b r, R106.candidate false b r 13 false=none := by decide +kernel
  have die : step (R106.candidate false b r) (13,zero)=none := by
    simp [step,zero,no]
  cases t with
  | zero => exact ⟨fun _ => ⟨rfl,rfl,rfl⟩,fun _ => ⟨_,rfl,die⟩⟩
  | succ t =>
    refine ⟨?_,by simp⟩
    rintro ⟨z,g,_⟩
    rw [Nat.add_comm,iter_add] at g
    change (step _ _).bind _=_ at g
    rw [die] at g;contradiction

theorem immediate {m : Table} {x : Tape} (p : R106.Plays m x)
    (f : ¬ R106.Many x 456) {s : Fin 16} {t : ℕ} (h : Stops (step m) (s,zero) t) :
    t=0 := by
  obtain ⟨a,b,r,rfl,_⟩ := (R106.classify m x f).mp p
  exact ((blank _ _ _ _ _).mp h).2.2
end Pair106
#print axioms Pair106.blank
#print axioms Pair106.immediate
