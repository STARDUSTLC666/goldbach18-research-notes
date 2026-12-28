import LongTail
import LongTape
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state controller
starts in A, retains the original pair encoding and provides a complete
trial at both entries. Its right-composite branch is defective.
-/
/-!
# Monitor standard inputs at every single transition

The monitor stops before taking an outgoing transition from any exact
standard pair which fails a predicate. Projecting a monitored execution
to the original relative tape certifies absence at *all* earlier times.
-/
set_option autoImplicit false
set_option maxHeartbeats 2100000
namespace TM17.Long.Watch

abbrev Permit := Config 17 → Prop

def Safe (u : Permit) (x : Tape 17) : Prop :=
  ∀ i j : ℕ, 1≤i → view x=pair i j → u (view x)

open Classical in
noncomputable def guardedStep (u : Permit) (x : Tape 17) : Option (Tape 17) :=
  if x.s=1 then
    if x.here then finiteStep table x
    else if Safe u x then finiteStep table x else none
  else finiteStep table x

noncomputable def monitored (u : Permit) (x : Tape 17) (n : ℕ) : Option (Tape 17) :=
  Nat.rec (motive := fun _ => Option (Tape 17)) (some x)
    (fun _ prev => prev.bind (guardedStep u)) n

def Track (u : Permit) (n : ℕ) (x y : Tape 17) : Prop := monitored u x n=some y

variable {u : Permit} {n m : ℕ} {x y z : Tape 17}

theorem onOther (h : x.s≠1 ∨ x.here=true) : Safe u x := by
  intro i j h0 eq
  have a : x.s=1 := congrArg Prod.fst eq
  have b : (view x).2 0=(pair i j).2 0 := congrArg (fun c : Config 17 => c.2 0) eq
  have b' : x.here=false := b.trans (by apply decide_eq_false;omega)
  rcases h with h|h
  · exact (h a).elim
  · rw [h] at b'; contradiction

theorem guarded (h : Safe u x) : guardedStep u x=finiteStep table x := by
  simp [guardedStep,h]

theorem fromGuard (h : guardedStep u x=some y) : Safe u x ∧ finiteStep table x=some y := by
  have clear : Safe u x := by
    by_cases hs : x.s=1
    · cases hb : x.here with
      | true => exact onOther (.inr hb)
      | false =>
        by_contra bad
        simp [guardedStep,hs,hb,bad] at h
    · exact onOther (.inl hs)
  rw [guarded clear] at h
  exact ⟨clear,h⟩

theorem Track.plus (a : Track u n x y) (b : Track u m y z) : Track u (n+m) x z := by
  have eq (t : ℕ) : monitored u x (n+t)=monitored u y t := by
    induction t with
    | zero => exact a
    | succ t ih =>
      change (monitored u x (n+t)).bind _=(monitored u y t).bind _
      rw [ih]
  unfold Track
  rw [eq]
  exact b

theorem Track.time (a : Track u n x y) (e : n=m) : Track u m x y := e ▸ a

theorem Track.run (a : Track u n x y) : Go table n x y := by
  induction n generalizing y with
  | zero => exact a
  | succ n ih =>
    change (monitored u x n).bind (guardedStep u)=some y at a
    obtain ⟨w,h,k⟩ := Option.bind_eq_some_iff.mp a
    change (iterate table x n).bind (finiteStep table)=some y
    exact Option.bind_eq_some_iff.mpr ⟨w,ih h,(fromGuard k).2⟩

theorem Track.earlier (a : Track u n x y) (lt : m<n) :
    ∃ w, TM17.run table (view x) m=some (view w) ∧ Safe u w := by
  induction n generalizing y with
  | zero => omega
  | succ n ih =>
    change (monitored u x n).bind (guardedStep u)=some y at a
    obtain ⟨w,h,k⟩ := Option.bind_eq_some_iff.mp a
    by_cases e : m=n
    · subst m
      exact ⟨w,iterate_sound (Track.run h),(fromGuard k).1⟩
    · exact ih h (by omega)

theorem Track.allowed {i j : ℕ} (a : Track u n x y) (lt : m<n)
    (hi : 1≤i) (path : TM17.run table (view x) m=some (pair i j)) : u (pair i j) := by
  obtain ⟨w,h,ok⟩ := a.earlier lt
  rw [h] at path
  have e := Option.some.inj path
  exact e ▸ ok i j hi e

theorem Track.one (h : Safe u x) (a : Go table 1 x y) : Track u 1 x y := by
  change guardedStep u x=some y
  rw [guarded h]
  exact a

variable (u : Permit)

theorem Track.sweepR {s : Fin 17} {a b : Bool}
    (h : act table s a=some (b,true,s)) (ok : s≠1 ∨ a=true) (n : ℕ) (l r : Bits) :
    Track u n (R s l (rep a n r)) (R s (rep b n l) r) := by
  induction n generalizing l with
  | zero => rfl
  | succ n ih =>
    have st : Track u 1 (R s l (rep a (n+1) r)) (R s (b::l) (rep a n r)) :=
      Track.one (onOther ok) (Go.stepR h _ _)
    have g := st.plus (ih (b::l))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

theorem Track.sweepL {s : Fin 17} {a b : Bool}
    (h : act table s a=some (b,false,s)) (ok : s≠1 ∨ a=true) (n : ℕ) (l r : Bits) :
    Track u n (L s (rep a n l) r) (L s l (rep b n r)) := by
  induction n generalizing r with
  | zero => rfl
  | succ n ih =>
    have st : Track u 1 (L s (rep a (n+1) l) r) (L s (rep a n l) (b::r)) :=
      Track.one (onOther ok) (Go.stepL h _ _)
    have g := st.plus (ih (b::r))
    rw [rep_push, Nat.add_comm 1 n] at g
    exact g

theorem splitLeft (l r : Bits) (a b : ℕ) (lt : a+1<b)
    (ha : l[a]?.getD false=true) (hb : l[b]?.getD false=true) :
    Safe u (R 1 l (false::r)) := by
  intro i j _ eq
  change (view (R (1:Fin 17) l (false::r))).2 (.negSucc a)=true at ha
  change (view (R (1:Fin 17) l (false::r))).2 (.negSucc b)=true at hb
  rw [eq] at ha hb
  simp only [pair,decide_eq_true_eq] at ha hb
  exfalso;omega

theorem splitRight (l r : Bits) (a b : ℕ) (lt : a<b)
    (ha : r[a]?.getD false=false) (hb : r[b]?.getD false=true) :
    Safe u (R 1 l (false::r)) := by
  intro i j _ eq
  change (view (R (1:Fin 17) l (false::r))).2 ((a+1:ℕ):ℤ)=false at ha
  change (view (R (1:Fin 17) l (false::r))).2 ((b+1:ℕ):ℤ)=true at hb
  rw [eq] at ha hb
  exfalso
  apply Bool.eq_false_iff.mp ha
  simp only [pair,decide_eq_true_eq] at hb ⊢
  omega

theorem retrySafe (e t : ℕ) (l r : Bits) :
    Safe u (Split.trial e (t+1) l r) := by
  apply splitLeft u _ _ (e+1) (e+3) (by omega)
  · simp [read_rep]
  · simp [read_rep]

theorem nextSafe (e : ℕ) (r x : Bits) :
    Safe u (Split.trial e 0 (true::x) r) := by
  apply splitLeft u _ _ (e+1) (e+4) (by omega)
  · simp [read_rep]
  · simp [read_rep]

theorem wrapSafe (a s t : ℕ) (hs : 1≤s) (l r : Bits) :
    Safe u (R 1 (zero (a+1) (true::zero s (one (t+1) (false::l)))) (false::r)) := by
  apply splitLeft u _ _ (a+1) (a+2+s) (by omega)
  · simp [read_rep]
  · rw [read_rep]
    right
    refine ⟨by omega,?_⟩
    rw [show a+2+s-(a+1)=s+1 by omega,List.getElem?_cons_succ]
    simp [read_rep]

theorem dirtySafe (p q k : ℕ) (l r : Bits) :
    Safe u (pairZ p q l (one (k+1) r)) := by
  apply splitRight u _ _ q (q+1) (by omega)
  · exact Bool.eq_false_iff.mpr (by simp [read_rep])
  · simp [read_rep]

end TM17.Long.Watch
#print axioms TM17.Long.Watch.Track.allowed
#print axioms TM17.Long.Watch.dirtySafe

