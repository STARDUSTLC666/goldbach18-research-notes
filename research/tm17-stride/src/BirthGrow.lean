import BirthPath
/-! Re-entry into the trial counter on a right block of unbounded length.
The low divisors actually encountered must be checked at every return. -/
set_option autoImplicit false
set_option maxHeartbeats 2700000
namespace TM17.Stride.Birth
open Dual (Slot signal terminal pair' counter gate)

def leftBlock (p : ℕ) : Bits := one p (zero 6 [])
def block (p k m : ℕ) := window 9 (false::false::one k (false::leftBlock p)) false m

/-- Starting with a nonstandard number of used counter cells. -/
theorem tally (e i s t : ℕ) (l r : Bits) :
    Run (board none) (counter 0 e s (t+i) l r)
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
      exact h.trans (Run.ofGo (wrap none e (s+i) t l r))
    · rw [Nat.mod_eq_of_lt (by omega : i%(e+1)+1<e+1),
        show e-(i%(e+1)+1)=e-i%(e+1)-1 by omega]
      rw [show e-i%(e+1)=e-i%(e+1)-1+1 by omega] at h
      exact h.trans (Run.ofGo (increment none _ _ _ _ l r))

theorem lower (b s t : ℕ) (l r : Bits) (ok : t%(b+2)≠b+1) :
    Run (board none) (counter 0 (b+1) s t l r) (counter 0 b 1 (t+s) l r) := by
  have g := tally (b+1) t s 0 l r
  rw [Nat.zero_add,Nat.add_comm s] at g
  have bound := Nat.mod_lt t (by omega : 0<b+2)
  rw [show b+1-t%(b+2)=b-t%(b+2)+1 by omega] at g
  have rty := retry none (t%(b+2)) (b-t%(b+2)) (t+s) l r
  rw [show t%(b+2)+(b-t%(b+2))=b by omega] at rty
  exact g.trans (Run.ofGo (rty.plus (beginTrial none b (t+s) l r)))

def edge (k : ℕ) (l r : Bits) : Tape 17 := R 3 (one k (false::l)) (false::r)
theorem complete (s t : ℕ) (l r : Bits) :
    Run (board none) (counter 0 0 s t l r) (edge (t+s+2) l r) := by
  have g := tally 0 t s 0 l r
  rw [Nat.zero_add,Nat.mod_one,Nat.sub_zero,Nat.add_comm s] at g
  have f := found none 0 (t+s) l r
  rw [Nat.zero_add] at f
  unfold gate at f
  rw [Nat.sub_zero] at f
  exact g.trans (Run.ofGo f)

theorem plain (p s t m : ℕ) :
    Run (board none) (counter 0 0 s t (leftBlock p) (zero (m+2) []))
      (block p (t+s+2) m) := by
  have finish : Go (board none) 2 (edge (t+s+2) (leftBlock p) (zero (m+2) []))
      (block p (t+s+2) m) := rfl
  exact (complete s t _ _).trans (Run.ofGo finish)

theorem extra (p s t m : ℕ) :
    Run (board none) (counter 0 0 s t (leftBlock p) (true::zero (m+4) []))
      (block p (t+s+5) m) := by
  have h : Go (board none) 6 (edge (t+s+2) (leftBlock p) (true::zero (m+4) []))
      (counter 0 0 2 (t+s+1) (leftBlock p) (zero (m+2) [])) := rfl
  exact ((complete s t _ _).trans (Run.ofGo h)).trans (plain p 2 (t+s+1) m)


theorem unitClean (n m : ℕ) : Clean (view (block 0 n m)) := by
  refine Or.inr ⟨rfl,?_⟩
  intro i j lo le
  obtain ⟨a,rfl⟩ : ∃ a,i=a+3 := ⟨i-3,by omega⟩
  obtain ⟨b,rfl⟩ : ∃ b,j=b+3 := ⟨j-3,by omega⟩
  change (rep true n (zero 7 []))[b]?.getD false=true →
         (rep true n (zero 7 []))[a]?.getD false=true
  have zz : ∀ k, (zero 7 [])[k]?.getD false=false := allZero_zero 7 allZero_nil
  simp [read_rep,zz]
  omega

def seed (n : ℕ) : Config 17 := view (block 0 n 24)
def From (o : Slot) (n : ℕ) := Result o (seed n)

theorem sustain (o : Slot) (k d : ℕ)
    (advance : ∀ u : ℕ, ∃ y t z, finiteStep (board o) (block 0 (d*u+k) 24)=some y ∧
      Go (board none) t y z ∧
      Run (board none) z (block 0 (d*u+k+d) (24-d))) : From o k none := by
  apply forever (P := fun c => ∃ u, c=view (block 0 (d*u+k) 24)) _ ⟨0,by simp [seed]⟩
  rintro _ ⟨u,rfl⟩
  obtain ⟨y,t,z,h,step0,j,g⟩ := advance u
  have begin : Path o 1 (view (block 0 (d*u+k) 24)) (view y) := by
    refine ⟨iterate_sound (M:=board o) (n:=1) h,?_⟩
    intro i lt
    rw [show i=0 by omega]
    exact ⟨_,rfl,unitClean _ _⟩
  refine ⟨_,1+(t+j),by omega,begin.join (quiet o (step0.plus g)),u+1,?_⟩
  rw [Nat.mul_succ,show d*u+d+k=d*u+k+d by omega]
  unfold block
  exact (trim _ _ _ _).trans (trim _ _ _ _).symm

end TM17.Stride.Birth
#print axioms TM17.Stride.Birth.sustain
