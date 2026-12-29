import SoloDrift
/-! Soundness of the first-read reduction. Subsequent uses of the edited
entry execute the modified instruction again. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
namespace TM17.Solo.Edit
variable {s : State} {m : Machine 17} {x : Tape 17} {k : Key} {v : Action}
  {n t : ℕ} {l : List Key}

theorem notOk (h : view x=row 6) : ok x=false := by
  let inspect (u : Config 17) := u.1 != 12 ||
    !(u.2 0 && !(u.2 1) && u.2 (-1) && u.2 (-3) && u.2 2 && u.2 3 && u.2 4)
  change inspect (view x)=false
  rw [h]
  rfl

theorem successor (m : Machine 17) (x : Tape 17) (t : ℕ) :
    run m (view x) (t+1) = (finiteStep m x).bind (fun y => run m (view y) t) := by
  rw [Nat.add_comm t 1,run_add]
  cases e : finiteStep m x with
  | some y =>
    have a : run m (view x) 1=some (view y) := iterate_sound
      (show iterate m x 1=some y from e)
    rw [a];rfl
  | none =>
    have g : act m x.s x.here=none := by
      unfold finiteStep at e
      exact Option.map_eq_none_iff.mp e
    have f : run m (view x) 1=none := by
      change step m (view x)=none
      apply Option.map_eq_none_iff.mpr
      exact g
    rw [f];rfl

theorem soundPath {u : ℕ → Bool} (a : path m u n x=true) (lt : t≤n)
    (hit : run m (view x) t=some (row 6)) : u (n-t)=true := by
  induction n generalizing t x with
  | zero =>
    obtain rfl : t=0 := by omega
    rw [path,notOk (Option.some.inj hit),Bool.false_or] at a
    exact a
  | succ n ih =>
    rw [path,Bool.and_eq_true] at a
    obtain ⟨good,next⟩ := a
    cases t with
    | zero =>
      rw [notOk (Option.some.inj hit),Bool.false_or] at good
      exact good
    | succ t =>
      rw [successor] at hit
      obtain ⟨y,e,h⟩ := Option.bind_eq_some_iff.mp hit
      rw [e] at next
      simpa only [Nat.succ_sub_succ_eq_sub] using ih next (by omega : t≤n) h

theorem normal (h : code x≠k) : finiteStep (edit k v) x=finiteStep table x := by
  rcases x with ⟨q,l,b,r⟩
  rcases k with ⟨j,c⟩
  by_cases e : q=j
  · subst q
    cases b <;> cases c <;> simp_all [code,finiteStep,edit]
  simp [finiteStep,edit,e]

theorem missing : finiteStep (edit (code x) none) x=none := by
  rcases x with ⟨q,l,b,r⟩
  cases b <;> simp [finiteStep,edit,code]

theorem soundScan (a : scan s n x l=true) (unseen : k ∉ l) (lt : t≤n)
    (hit : run (edit k v) (view x) t=some (row 6)) :
    allowed s k v (n-t) := by
  induction n generalizing t x l with
  | zero =>
    obtain rfl : t=0 := by omega
    rw [scan,notOk (Option.some.inj hit)] at a
    contradiction
  | succ n ih =>
    rw [scan,Bool.and_eq_true,Bool.and_eq_true] at a
    obtain ⟨⟨good,test⟩,next⟩ := a
    cases t with
    | zero => rw [notOk (Option.some.inj hit)] at good;contradiction
    | succ t =>
      by_cases e : code x=k
      · subst k
        cases v with
        | none => rw [successor,missing] at hit;contradiction
        | some w =>
          obtain ⟨b,d,j⟩ := w
          have f := of_decide_eq_true ((Bool.or_eq_true _ _).mp test |>.resolve_left
            (fun p => unseen (of_decide_eq_true p))) b d j
          have yes := soundPath (m:=edit (code x) (some (b,d,j))) f lt hit
          exact of_decide_eq_true yes
      rw [successor,normal e] at hit
      obtain ⟨y,g,h⟩ := Option.bind_eq_some_iff.mp hit
      rw [g] at next
      have notMem : k ∉ code x::l := by simp [unseen,Ne.symm e]
      simpa only [Nat.succ_sub_succ_eq_sub] using ih next notMem (by omega : t≤n) h

end TM17.Solo.Edit
