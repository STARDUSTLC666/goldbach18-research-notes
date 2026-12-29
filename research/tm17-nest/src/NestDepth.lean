import NestDescend
/-! Every positive odd remainder occurs below arbitrarily many saved
primes. A common multiple supplies a prime-free interval. -/
set_option autoImplicit false
set_option maxHeartbeats 3000000
namespace TM17.Nest

def save : List ℕ → Bits → Bits
  | [], l => l
  | p::ps, l => save ps (frame p l)

inductive Chain : ℕ → List ℕ → ℕ → Prop
  | done (t : ℕ) : Chain t [] t
  | more {n p u t : ℕ} {ps : List ℕ} (near : Nearest p n)
      (eq : n=p+u+1) (tail : Chain u ps t) : Chain n (p::ps) t

variable {n t : ℕ} {ps : List ℕ}

theorem Chain.run (h : Chain n ps t) (l r : Bits) :
    Run machine (front n l (zero ps.length r)) (front t (save ps l) r) := by
  induction h generalizing l with
  | done => exact Run.refl _
  | more near eq _ ih =>
    exact (push near eq l _).trans_run (ih _)|>.run

theorem Chain.sum (h : Chain n ps t) :
    n=ps.sum+ps.length+t ∧ ∀ p ∈ ps, Nat.Prime p := by
  induction h with
  | done => simp
  | @more n p u t ps near eq _ ih =>
    rw [List.sum_cons,List.length_cons]
    exact ⟨by omega, by
      intro j hj
      rcases List.mem_cons.mp hj with rfl|hj
      · exact near.prime
      exact ih.2 j hj⟩

theorem multiple (m : ℕ) : ∃ z : ℕ, 3≤z ∧ ∀ i, 1≤i → i≤m → i∣z := by
  induction m with
  | zero => exact ⟨3,le_rfl,by intros;omega⟩
  | succ m ih =>
    obtain ⟨z,hz,h⟩ := ih
    refine ⟨z*(m+1),by rw [Nat.mul_succ]; omega,?_⟩
    intro i lo hi
    rcases hi.eq_or_lt with rfl|lt
    · exact dvd_mul_left _ _
    exact dvd_mul_of_dvd_left (h i lo (by omega)) _

theorem space (t : ℕ) : ∃ p, 3≤p ∧ Nearest p (p+t+1) := by
  obtain ⟨z,hz,dvd⟩ := multiple (t+2)
  obtain ⟨p,hp,h⟩ := nearest (show 3≤z+1 by omega)
  refine ⟨p,hp,h.prime,by omega,?_⟩
  intro j lo hi
  by_cases small : j≤z+1
  · exact h.gap j lo small
  have bound := h.le
  have dz := dvd (j-z) (by omega) (by omega)
  have dj := Nat.dvd_add dz (dvd_refl (j-z))
  rw [show z+(j-z)=j by omega] at dj
  exact Nat.not_prime_of_dvd_of_ne dj (by omega) (by omega)

theorem towers (k t : ℕ) (odd : t%2=1) :
    ∃ n ps, n%2=1 ∧ ps.length=k ∧ Chain n ps t := by
  induction k with
  | zero => exact ⟨t,[],odd,rfl,Chain.done _⟩
  | succ k ih =>
    obtain ⟨u,ps,ou,len,tail⟩ := ih
    obtain ⟨p,hp,h⟩ := space u
    obtain ⟨j,hj⟩ := h.prime.odd_of_ne_two (by omega)
    exact ⟨p+u+1,p::ps,by omega,by rw [List.length_cons,len],Chain.more h rfl tail⟩

theorem zeroSize (n : ℕ) (l : Bits) :
    (zero n l).length=n+l.length ∧ (zero n l).count true=l.count true := by
  induction n with
  | zero => simp [zero,rep]
  | succ n ih =>
    change (false::zero n l).length=_ ∧ (false::zero n l).count true=_
    rw [List.length_cons]
    exact ⟨by omega,by simp [ih.2]⟩

theorem saved (ps : List ℕ) (l : Bits) :
    (save ps l).length=ps.sum+2*ps.length+l.length ∧
    (save ps l).count true=ps.length+l.count true := by
  induction ps generalizing l with
  | nil => simp [save]
  | cons p ps ih =>
    obtain ⟨a,b⟩ := ih (frame p l)
    unfold frame at a b
    rw [(zeroSize _ _).1] at a
    rw [(zeroSize _ _).2] at b
    rw [save,List.sum_cons,List.length_cons]
    unfold frame
    simp only [List.length_cons,List.count_cons] at a b
    simp at a b
    exact ⟨by omega,by omega⟩

end TM17.Nest
#print axioms TM17.Nest.Chain.run
#print axioms TM17.Nest.Chain.sum
#print axioms TM17.Nest.space
#print axioms TM17.Nest.towers
#print axioms TM17.Nest.saved
