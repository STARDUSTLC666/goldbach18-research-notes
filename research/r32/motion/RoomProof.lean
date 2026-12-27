import RoomView
/-! Reflection in both directions. The first theorem works with
unseen exterior cells. The second works with a completely fixed window. -/
set_option autoImplicit false
set_option maxHeartbeats 3800000
set_option maxRecDepth 16000
namespace New18.Room
open Motion
variable {x : FullConf} {q n i j : ℕ} {l r : Tape}

lemma branchR (d : dir x=true) (n q : ℕ) (l r : Tape) :
    possible (n+1) q x.1 l (x.2 0) r =
      extend r q (fun b rs u => !(hit x.1 (x.2 0) b) &&
        possible n u (fullStep x).1 ((Motion.code x).1::l) b rs) := by
  rw [possible]
  unfold dir Motion.code at d
  rw [d];rfl

lemma branchL (d : dir x=false) (n q : ℕ) (l r : Tape) :
    possible (n+1) q x.1 l (x.2 0) r =
      extend l q (fun b ls u => !(hit x.1 (x.2 0) b) &&
        possible n u (fullStep x).1 ls b ((Motion.code x).1::r)) := by
  rw [possible]
  unfold dir Motion.code at d
  rw [d];rfl

private lemma grow {a : Tape} (b : Bool) {f : Bool → Tape → ℕ → Bool}
    (known : ∀ v vs, a=v::vs → b=v) (fresh : a=[] → 0<q)
    (cont : ∀ u, a.tail.length+u+1=a.length+q → f b a.tail u=true) :
    extend a q f=true := by
  cases a with
  | cons v vs =>
    rw [extend,←known v vs rfl]
    exact cont q (by simp;omega)
  | nil =>
    cases q with
    | zero => exact False.elim ((fresh rfl).false)
    | succ q =>
      have h := cont q (by simp)
      rw [extend,Bool.or_eq_true]
      cases b with
      | false => exact .inl h
      | true => exact .inr h

private lemma fixed {a : Tape} (b : Bool) {f : Bool → Tape → ℕ → Bool}
    (known : ∀ v vs, a=v::vs → b=v) (h : extend a 0 f=true) :
    0<a.length ∧ f b a.tail 0=true := by
  cases a with
  | nil => cases h
  | cons v vs =>
    rw [known v vs rfl]
    exact ⟨by simp,h⟩

theorem cover (h : Stay x i j n) (v : View x l r) (a : l.length≤ i)
    (b : r.length≤j) (e : l.length+r.length+q=i+j) :
    possible n q x.1 l (x.2 0) r=true := by
  induction n generalizing x i j l r q with
  | zero => rfl
  | succ n ih =>
    cases d : dir x with
    | true =>
      obtain ⟨p,z,w⟩ := (step_right d).mp h
      rw [branchR d]
      apply grow ((fullStep x).2 0)
      · rintro _ _ rfl
        exact right_head v d
      · rintro rfl;simp at *;omega
      intro u g
      rw [(hit_clear _).mpr z,Bool.not_false,Bool.true_and]
      apply ih w (v.right d)
      all_goals simp only [List.length_cons,List.length_tail] at *;omega
    | false =>
      obtain ⟨p,z,w⟩ := (step_left d).mp h
      rw [branchL d]
      apply grow ((fullStep x).2 0)
      · rintro _ _ rfl
        exact left_head v d
      · rintro rfl;simp at *;omega
      intro u g
      rw [(hit_clear _).mpr z,Bool.not_false,Bool.true_and]
      apply ih w (v.left d)
      all_goals simp only [List.length_cons,List.length_tail] at *;omega

theorem realize (v : View x l r) (h : possible n 0 x.1 l (x.2 0) r=true) :
    Stay x l.length r.length n := by
  induction n generalizing x l r with
  | zero => exact zero _ _ _
  | succ n ih =>
    cases d : dir x with
    | true =>
      rw [branchR d] at h
      obtain ⟨p,b⟩ := fixed ((fullStep x).2 0) (by rintro _ _ rfl;exact right_head v d) h
      rw [Bool.and_eq_true] at b
      have y := ih (v.right d) b.2
      rw [List.length_cons,List.length_tail] at y
      exact (step_right d).mpr ⟨p,(hit_clear _).mp (by simpa using b.1),y⟩
    | false =>
      rw [branchL d] at h
      obtain ⟨p,b⟩ := fixed ((fullStep x).2 0) (by rintro _ _ rfl;exact left_head v d) h
      rw [Bool.and_eq_true] at b
      have y := ih (v.left d) b.2
      rw [List.length_cons,List.length_tail] at y
      exact (step_left d).mpr ⟨p,(hit_clear _).mp (by simpa using b.1),y⟩

end New18.Room
#print axioms New18.Room.cover
#print axioms New18.Room.realize
