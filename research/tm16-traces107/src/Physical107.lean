import Unique107
import Lanes107
/-! Read the classified tables as partial machines on the two-way
head-relative tape. The blank observation includes only write and
movement at each step. -/
set_option autoImplicit false
set_option maxHeartbeats 18000000
namespace Shape107
open ZeroStart QuickStream
def jump (m : Table) (x : X) : Option X := (m x.1 (x.2 0)).map (place x.2)
def remap (e : S → S) (x : X) : X := (e x.1,x.2)
def actual (m : Table) (s : S) (t : ℕ) := iter (jump m) (s,fun _ => false) t
def obsAt (m : Table) (s : S) (t : ℕ) : Option (Bool × Bool) :=
  (actual m s t).bind fun x => (m x.1 (x.2 0)).map inkDir

theorem carry {m : Table} {v : V} {e : S → S} (a : arc v e m) (x : X) :
    jump m (remap e x)=some (remap e (step v x)) := by
  change (m (e x.1) (x.2 0)).map (place x.2)=_
  rw [a]; rfl

theorem tracking {m : Table} {v : V} {e : S → S} (a : arc v e m) (t : ℕ) :
    actual m (e 0) t=some (remap e (atTime v t)) := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (actual m (e 0) t).bind (jump m)=_
    rw [ih,Option.bind_some,time_succ,carry a]

theorem transported {m : Table} {s : S} {v : V} (a : Same m s v) (t : ℕ) :
    obsAt m s t=some (emit v t) := by
  obtain ⟨e,_,rfl,h⟩ := a
  rw [obsAt,tracking (v:=v) h,Option.bind_some,remap]
  simp only [h _ _,Option.map_some,inkDir,emit,lane]

def record (m : Table) (s : S) (n : ℕ) := ∀ i, i<n →
    obsAt m s i=some (ink (16+i),right (16+i))

theorem fromView (m : Table) (z : Z) :
    jump m (z.state,cells z.back z.fore)=
    (tick m z).map (fun w => (w.state,cells w.back w.fore)) := by
  obtain ⟨s,l,r⟩ := z
  have p : cells l r 0=front r := List.headD_eq_getD.symm
  simp only [jump,tick,p]
  cases m s (front r) with
  | none => rfl
  | some act =>
    obtain ⟨w,d,q⟩ := act
    cases d
    · exact congrArg some (Prod.ext rfl (funext fun i => (move_l l r w i).symm))
    · exact congrArg some (Prod.ext rfl (funext fun i => (move_r l r w i).symm))

def seen (m : Table) (x : X) (i : ℕ) :=
  (iter (jump m) x i).bind fun y => (m y.1 (y.2 0)).map inkDir

theorem stack (m : Table) (z : Z) (k n : ℕ) :
    check m z k n=true ↔
      ∀ i, i<n → seen m (z.state,cells z.back z.fore) i=some (ink (k+i),right (k+i)) := by
  induction n generalizing z k with
  | zero => simp [check]
  | succ n ih =>
    let x : X := (z.state,cells z.back z.fore)
    have p : cells z.back z.fore 0=front z.fore := List.headD_eq_getD.symm
    have h : seen m x 0=(m z.state (front z.fore)).map inkDir := by
      change (m z.state (cells z.back z.fore 0)).map _=_
      rw [p]
    rw [check]
    cases a : m z.state (front z.fore) with
    | none =>
      rw [a] at h
      exact ⟨by simp,fun u => by have := u 0 (by omega);rw [show (z.state,cells z.back z.fore)=x from rfl,h] at this;contradiction⟩
    | some val =>
      obtain ⟨w,d,s⟩ := val
      rw [a,Option.map_some] at h
      let y := swing z.back z.fore (w,d,s)
      have g : iter (jump m) x 1=some (y.state,cells y.back y.fore) := by
        change jump m (z.state,cells z.back z.fore)=_
        rw [fromView,tick,a];rfl
      have go (i : ℕ) : seen m x (i+1)=seen m (y.state,cells y.back y.fore) i := by
        rw [seen,Nat.add_comm i 1,iter_add,g,Option.bind_some];rfl
      simp only [Bool.and_eq_true,beq_iff_eq]
      rw [ih]
      constructor
      · rintro ⟨⟨e,f⟩,r⟩ i l
        cases i with
        | zero => simpa [inkDir,e,f] using h
        | succ i =>
          rw [show (z.state,cells z.back z.fore)=x from rfl,go,show k+(i+1)=k+1+i by omega]
          exact r i (by omega)
      · intro b
        have st := (h.symm.trans (b 0 (by omega)))
        refine ⟨by simpa [inkDir] using st,?_⟩
        intro i l
        have r := (go i).symm.trans (b (i+1) (by omega))
        rw [show k+1+i=k+(i+1) by omega]; exact r

theorem physical (m : Table) (s : S) (n : ℕ) : plays m s n ↔ record m s n := by
  have f : cells [] []=(fun _ => false) := by funext i;cases i <;> simp [cells]
  unfold plays
  rw [stack]
  simp only [seed,f]
  rfl
end Shape107
#print axioms Shape107.transported
#print axioms Shape107.physical
