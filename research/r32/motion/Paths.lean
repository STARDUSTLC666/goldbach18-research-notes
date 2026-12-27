import Base
/-! Stop at any O to measure the mandatory initial part of a block. -/
namespace New18
set_option autoImplicit false
set_option maxHeartbeats 3000000
set_option maxRecDepth 4096

def mask (x : Conf) : Conf := if x.s = .O then x else step x
def Track (x y : Conf) (n : ℕ) := run mask x n = y

variable {x y v : Conf} {m n : ℕ}
theorem Track.next (a : Track x y m) (b : Track y v n) : Track x v (m+n) := by
  unfold Track at *
  rw [run_add,a,b]

theorem Track.erase (a : Track x y m) (neq : y.s ≠ .O) :
    run step x m = y ∧ ∀ i, i≤m → (run step x i).s ≠ .O := by
  unfold Track at a
  induction m generalizing y with
  | zero => subst y; exact ⟨rfl,fun i h => by rw [show i=0 by omega]; exact neq⟩
  | succ m ih =>
    have h : (run mask x m).s ≠ .O := by
      intro e
      rw [run,mask,ite_eq_left e] at a
      exact neq ((congrArg Conf.s a.symm).trans e)
    obtain ⟨e,p⟩ := ih rfl h
    rw [run,mask,ite_eq_right h,← e] at a
    refine ⟨a,fun i hi => ?_⟩
    by_cases u : i=m+1
    · rw [u,run,a];exact neq
    exact p i (by omega)

theorem Track.go (a : Track x y m) (neq : y.s ≠ .O) : Go x y := ⟨m,(a.erase neq).1⟩

theorem rt {s t : State} {a b : Bool} (no : s≠.O)
    (h : action s a = (b,true,t)) (l r : Tape) :
    Track (R s l (a::r)) (R t (b::l) r) 1 := by
  change mask (R s l (a::r)) = _
  rw [mask,ite_eq_right (show (R s l (a::r)).s ≠ .O from no),rstep h]
theorem lt {s t : State} {a b : Bool} (no : s≠.O)
    (h : action s a = (b,false,t)) (l r : Tape) :
    Track (L s (a::l) r) (L t l (b::r)) 1 := by
  change mask (L s (a::l) r) = _
  rw [mask,ite_eq_right (show (L s (a::l) r).s ≠ .O from no),lstep h]

theorem rs {s : State} {a b : Bool} (no : s≠.O)
    (h : action s a = (b,true,s)) (n : ℕ) (l r : Tape) :
    Track (R s l (List.replicate n a ++ r)) (R s (List.replicate n b ++ l) r) n := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have v := (rt no h _ _).next (ih (b::l))
    rw [Nat.add_comm 1] at v
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact v

theorem ls {s : State} {a b : Bool} (no : s≠.O)
    (h : action s a = (b,false,s)) (n : ℕ) (l r : Tape) :
    Track (L s (List.replicate n a ++ l) r) (L s l (List.replicate n b ++ r)) n := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    rw [List.replicate_succ, List.cons_append]
    have v := (lt no h _ _).next (ih (b::r))
    rw [Nat.add_comm 1] at v
    rw [List.replicate_succ',List.append_assoc,List.singleton_append]
    exact v
end New18
