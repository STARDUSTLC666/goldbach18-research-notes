import FlowPhase58
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 16000
namespace New18.Room.Flow59
open Head Rotor34 Flow41 Orbit31 Control Contact36 Flow58
variable {i j k t u a b n m s p q : ℕ} {X Y Z : Conf} {c d e f l h : ℤ}


def Rise (c : ℤ) (t : ℕ) := Flow41.square t c=false ∧ Flow41.square (t+1) c=true

lemma counted (h : Rise c i) (a : t ≤ i) :
    pulse c t (i+1-t)=pulse c t (i-t)+1 := by
  rw [show i+1-t=i-t+1 by omega,Flow58.pulse,Nat.add_sub_of_le a,
    ite_eq_left (show Flow41.square i c=false ∧ Flow41.square (i+1) c=true from h)]

lemma two (a : t ≤ i) (b : i < j) (d : j<t+n)
    (x : Rise c i) (y : Rise c j) : 2≤pulse c t n := by
  have p := counted x a
  have q := counted y (show t ≤ j by omega)
  have := pulse_mono c t (show i+1-t ≤ j-t by omega)
  have := pulse_mono c t (show j+1-t≤n by omega)
  omega

lemma unique (a : t ≤ i) (b : i<t+n) (f : t ≤ j) (d : j<t+n)
    (x : Rise c i) (y : Rise c j) (g : pulse c t n=1) : i=j := by
  rcases lt_trichotomy i j with h|h|h
  · have := two a h d x y;omega
  · exact h
  have := two f h b y x;omega

/-- After a pair has been reached, no new 1 at its west neighbour
can survive for five sampled times. -/
theorem short_rise (v : Reached t (pair p q) c) (hp : 1≤p) (hq : 2≤q)
    (a : t ≤ i) (w : Rise (c-1) i) : Flow41.square (i+5) (c-1)=false := by
  induction p using Nat.strong_induction_on generalizing t q with
  | ind p ih =>
    have f := counted w a
    have e (u : Flow40.march p q ≤ i+1-t ∨ i+1-t ≤ Flow40.march p q) :
        1 ≤ spark (journal (pair p q) (-1) (Flow40.march p q)) := by
      rw [sensor v,show c-1-c= -1 by omega] at f
      rcases u with z|z
      · rw [stable hp hq z] at f;omega
      exact (show 1 ≤ spark (journal (pair p q) (-1) (i+1-t)) by omega).trans (spark_mono _ _ z)
    have g := e (le_total _ _)
    by_cases z : p=1
    · rw [z,Flow40.march,journal] at g
      exact (Nat.not_succ_le_zero _ g).elim
    have d : 2 ≤ p := by omega
    by_cases r : Flow40.tests p q
    · rw [Flow40.advance d,ite_eq_left r,add_zero,(good_visits d hq r).1,
        spark_add,spark_idle] at g
      exact (Nat.not_succ_le_zero _ g).elim
    by_cases b : i<t+Flow40.ticks p q
    · obtain ⟨j,l,y,z,h,m⟩ := exact_phase v d hq r
      have s : pulse (c-1) t (Flow40.ticks p q)=1 := by
        rw [sensor v,show c-1-c= -1 by omega,(miss_visits d hq r).1,missWord,
          spark_add,spark_idle]
        rfl
      rw [unique a b l (by omega) w ⟨z,h⟩ s]
      exact m
    have x := v.follow (down_box d hq r)
    rw [add_zero] at x
    exact ih (p-1) (by omega) x (by omega) (by omega) (by omega)

def Signal (c : ℤ) (t : ℕ) := 5 ≤ t ∧ Flow41.square t c=false ∧
  ∀ i, t-5 ≤ i → i < t → Flow41.square i c=true

open Finset

theorem no_later (v : Reached t (pair p q) c) (hp : 1≤p) (hq : 2≤q)
    (h : t < j) : ¬Signal (c-1) j := by
  rintro ⟨a,_,s⟩
  have y : Flow41.square t (c-1)=false := by
    rw [Flow41.square,v.bit,show c-1-c= -1 by omega];rfl
  let E := (Ico t j).filter fun m => Flow41.square m (c-1)=false
  have b : E.Nonempty := ⟨t,mem_filter.mpr ⟨mem_Ico.mpr ⟨le_rfl,h⟩,y⟩⟩
  let r := E.max' b
  obtain ⟨u,w⟩ := mem_filter.mp (E.max'_mem b)
  change Flow41.square r (c-1)=false at w
  have z : t ≤ r ∧ r < j := mem_Ico.mp u
  have m : r < j-5 := lt_of_not_ge fun e => by rw [s r e z.2] at w;contradiction
  have x (n : ℕ) (l : r<n) (p : n < j) : Flow41.square n (c-1)=true := by
    by_contra! d
    have g : n ≤ r := E.le_max' n (mem_filter.mpr ⟨mem_Ico.mpr ⟨by omega,p⟩,(Bool.not_eq_true _).mp d⟩)
    omega
  have f := short_rise v hp hq z.1 ⟨w,x (r+1) (by omega) (by omega)⟩
  rw [x (r+5) (by omega) (by omega)] at f
  contradiction

end New18.Room.Flow59
#print axioms New18.Room.Flow59.short_rise
#print axioms New18.Room.Flow59.no_later
