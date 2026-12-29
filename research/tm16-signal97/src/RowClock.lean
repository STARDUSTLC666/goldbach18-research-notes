import TmGoldbach17BlankSearch
/-!
A lower bound on the time of a successful or exhausted row in the
accepted machine of dukedomlyx with OpenAI Codex. The first G sweep
alone gives a quadratic lower bound for a run stopping on row n.
-/
set_option autoImplicit false
set_option maxHeartbeats 3000000

namespace TM17.RowClock
open ZeroStart ZeroStart.Glory ZeroStart.Ascent
open ZeroStart.Ascent.S

abbrev f := update machine
abbrev trace := iter f blank

theorem sweep (e i : ℕ) (le : i≤e) (l r : Bits) :
    ∃ z, iter (tick prog) (Lpos G (pad true e l) r) i=some z ∧ z.state=G := by
  induction i generalizing e r with
  | zero => exact ⟨_,rfl,rfl⟩
  | succ i ih =>
    obtain ⟨e,rfl⟩ : ∃ v, e=v+1 := ⟨e-1,by omega⟩
    rw [pad_s]
    have one : iter (tick prog) (Lpos G (true::pad true e l) r) 1 =
        some (Lpos G (pad true e l) (false::r)) := rfl
    obtain ⟨z,h,w⟩ := ih e (by omega) (false::r)
    exact ⟨z,by rw [Nat.add_comm i 1];exact followed one h,w⟩

theorem early (n i : ℕ) (big : 8≤n) (lo : 2≤ i) (hi : i≤n-2) :
    ∃ c, iter f (beginAt n) i=some c ∧ c.1=6 := by
  obtain ⟨a,rfl⟩ : ∃ a,n=a+8 := ⟨n-8,by omega⟩
  obtain ⟨k,rfl⟩ : ∃ k,i=2+k := ⟨i-2,by omega⟩
  let u := [false,false,false,false]
  let v := [true,false,true,false]
  have head : iter (tick prog) (point (a+8-2) 2 [] []) 2 =
      some (Lpos G (pad true (a+4) u) v) := by
    unfold point trial
    rw [pad_s]
    rfl
  obtain ⟨z,h,eq⟩ := sweep (a+4) k (by omega) u v
  refine ⟨picture number z,?_,?_⟩
  · unfold f beginAt
    rw [run_exact implements,followed head h]
    rfl
  change number z.state=6
  rw [eq]
  rfl

theorem charge (n t : ℕ) (big : 8≤n) (y : Whole) (ne : beginAt n ≠ y)
    (target : y.1=2 ∨ y.1=14) (h : iter f (beginAt n) t=some y) : n ≤ t+1 := by
  by_contra! short
  match t with
  | 0 => exact ne (Option.some.inj h)
  | 1 =>
    have hB : iter f (beginAt n) 1 =
        some (0, fun i : ℤ => if i+(-1)=0 then false else (beginAt n).2 (i+(-1))) := rfl
    rw [hB] at h
    obtain rfl := Option.some.inj h
    rcases target with bad|bad
    · exact (by decide : (0:Fin 17)≠2) bad
    exact (by decide : (0:Fin 17)≠14) bad
  | k+2 =>
    obtain ⟨c,e,w⟩ := early n (k+2) big (by omega) (by omega)
    rw [h] at e
    rw [Option.some.inj e] at target
    rcases target with h|h <;> rw [w] at h
    · exact (by decide : (6:Fin 17)≠2) h
    exact (by decide : (6:Fin 17)≠14) h

end TM17.RowClock
#print axioms TM17.RowClock.charge
