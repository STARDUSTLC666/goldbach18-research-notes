import DualLoop
/-! Re-entry into the trial counter on a right block of unbounded length.
The low divisors actually encountered must be checked at every return. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Dual.Reset

def leftBlock (p : ℕ) : Bits := one p (zero 6 [])
def block (p k m : ℕ) := window 9 (false::false::one k (false::leftBlock p)) false m

/-- Starting with a nonstandard number of used counter cells. -/
theorem tally (e i s t : ℕ) (l r : Bits) :
    Run (table idle) (counter 0 e s (t+i) l r)
      (counter (i%(e+1)) (e-i%(e+1)) (s+i) t l r) := by
  induction i generalizing t with
  | zero =>
    rw [Nat.zero_mod,Nat.sub_zero]
    exact Run.refl _
  | succ i ih =>
    rw [show t+(i+1)=t+1+i by omega,←Nat.mod_add_mod i (e+1) 1]
    have h := ih (t+1)
    have bound := Nat.mod_lt i (by omega : 0<e+1)
    by_cases edge : i%(e+1)=e
    · rw [edge,Nat.mod_self,Nat.sub_zero]
      rw [edge,Nat.sub_self] at h
      exact h.trans (Run.ofGo (wrap idle e (s+i) t l r))
    · rw [Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.trans (Run.ofGo (increment idle _ _ _ _ l r))

theorem lower (b s t : ℕ) (l r : Bits) (ok : t%(b+2)≠b+1) :
    Run (table idle) (counter 0 (b+1) s t l r) (counter 0 b 1 (t+s) l r) := by
  have g := tally (b+1) t s 0 l r
  rw [Nat.zero_add,Nat.add_comm s] at g
  have bound := Nat.mod_lt t (by omega : 0<b+2)
  rw [show b+1-t%(b+2)=b-t%(b+2)+1 by omega] at g
  have rty := retry idle (t%(b+2)) (b-t%(b+2)) (t+s) l r
  rw [show t%(b+2)+(b-t%(b+2))=b by omega] at rty
  exact g.trans (Run.ofGo (rty.plus (beginTrial idle b (t+s) l r)))

def edge (k : ℕ) (l r : Bits) : Tape 17 := R 3 (one k (false::l)) (false::r)
theorem complete (s t : ℕ) (l r : Bits) :
    Run (table idle) (counter 0 0 s t l r) (edge (t+s+2) l r) := by
  have g := tally 0 t s 0 l r
  rw [Nat.zero_add,Nat.mod_one,Nat.sub_zero,Nat.add_comm s] at g
  have f := found idle 0 (t+s) l r
  rw [Nat.zero_add] at f
  unfold gate at f
  rw [Nat.sub_zero] at f
  exact g.trans (Run.ofGo f)

theorem plain (p s t m : ℕ) :
    Run (table idle) (counter 0 0 s t (leftBlock p) (zero (m+2) []))
      (block p (t+s+2) m) := by
  have finish : Go (table idle) 2 (edge (t+s+2) (leftBlock p) (zero (m+2) []))
      (block p (t+s+2) m) := rfl
  exact (complete s t _ _).trans (Run.ofGo finish)

theorem extra (p s t m : ℕ) :
    Run (table idle) (counter 0 0 s t (leftBlock p) (true::zero (m+4) []))
      (block p (t+s+5) m) := by
  have h : Go (table idle) 6 (edge (t+s+2) (leftBlock p) (true::zero (m+4) []))
      (counter 0 0 2 (t+s+1) (leftBlock p) (zero (m+2) [])) := rfl
  exact ((complete s t _ _).trans (Run.ofGo h)).trans (plain p 2 (t+s+1) m)

theorem ignoresBlock (a : ℕ) (l : Bits) : gap (one a l) = gap l := by
  induction a with
  | zero => rfl
  | succ a ih => exact ih

theorem small (p k m : ℕ) (hp : short 9 (leftBlock p)=true) :
    safe (block p k m)=true := by
  unfold safe
  apply Bool.or_eq_true_iff.mpr
  right
  change gap (one k (false::leftBlock p))=true
  rw [ignoresBlock]
  exact hp

def jump (o : Hole) (n : ℕ) (a : Tape 17) :=
  (finiteStep (table o) a).bind (check o (n-1))

theorem jumpPath {o : Hole} {t : ℕ} {a b : Tape 17} (pos : 0<t)
    (valid : safe a=true) (h : jump o t a=some b) :
    Path o t (view a) (view b) := by
  obtain ⟨y,v,g⟩ := Option.bind_eq_some_iff.mp h
  have e : Path o 1 (view a) (view y) := by
    apply cert o 1 _ _
    change tick o a=_
    unfold tick
    rw [ite_eq_left valid]
    exact v
  have j := e.join (cert o (t-1) y b g)
  rwa [show 1+(t-1)=t by omega] at j


theorem sustain {o : Hole} {x : Config 17} {n : ℕ} (p k m d : ℕ)
    (pre : Path o n x (view (block p k m)))
    (hp : short 9 (leftBlock p)=true)
    (advance : ∀ u : ℕ, ∃ y t, 0<t ∧
      jump o t (block p (d*u+k) m)=some y ∧
      Run (table idle) y (block p (d*u+k+d) (m-d))) : Result o x none := by
  apply pre.lift
  apply forever (P := fun c => ∃ u, c=view (block p (d*u+k) m)) _ ⟨0,by simp⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨y,t,lt,h,j,g⟩ := advance u
  refine ⟨_,t+j,by omega,(jumpPath lt (small p _ _ hp) h).join (quiet o g),u+1,?_⟩
  rw [Nat.mul_succ,show d*u+d+k=d*u+k+d by omega]
  unfold block
  exact (trim _ _ _ _).trans (trim _ _ _ _).symm

end TM17.Dual.Reset
#print axioms TM17.Dual.Reset.lower
#print axioms TM17.Dual.Reset.extra
#print axioms TM17.Dual.Reset.sustain
