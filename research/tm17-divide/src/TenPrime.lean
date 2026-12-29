import TenCore
/-! Choosing M as the exit makes prime inputs enter a two-step loop.
Choosing F instead routes prime inputs to the right. In both variants
composites escape to the left, with no repeated configuration. -/
set_option autoImplicit false
set_option maxHeartbeats 2600000
namespace TM17.TenCore
open Orbit Split
variable {n a i j : ℕ}

def leftTail (r : Bits) (i : ℕ) := L (k:=10) 4 [] (one i (false::r))

theorem leftRun (d : Fin 10) (r : Bits) (i : ℕ) :
    Go (machine true d) i (leftTail r 0) (leftTail r i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g : Go (machine true d) 1 (leftTail r i) (leftTail r (i+1)) := rfl
    exact ih.plus g

theorem leftUnique (r : Bits) (h : view (leftTail r i)=view (leftTail r j)) : i=j := by
  have ne (i j : ℕ) (e : view (leftTail r i)=view (leftTail r j)) (lt : i<j) : False := by
    have q := congrArg (fun z : Config 10 => z.2 (.ofNat (i+1))) e
    change (one i (false::r))[i]?.getD false=(one j (false::r))[i]?.getD false at q
    have b : (one i (false::r))[i]?.getD false=true := by
      rw [q];exact (read_rep true j i _).mpr (Or.inl ⟨lt,rfl⟩)
    simp [one,read_rep] at b
  rcases lt_trichotomy i j with e|e|e
  · exact (ne i j h e).elim
  · exact e
  exact (ne j i h.symm e).elim

theorem leftDistinct (d : Fin 10) (r : Bits) {x : Config 10}
    (g : run (machine true d) x i=some (view (leftTail r 0))) :
    ¬Repeats (machine true d) x := by
  apply noRepeat g
  intro a b e
  rw [iterate_sound (leftRun d r a),iterate_sound (leftRun d r b)] at e
  exact leftUnique r (Option.some.inj e)

/-- Starting at G with a left block of ones. -/
theorem escape (d : Fin 10) (y : ℕ) (r : Bits) :
    Go (machine true d) (y+1) (L 3 (one y [false]) r) (leftTail (zero y r) 0) := by
  have scan := Go.sweepL (show act (machine true d) 3 true=some (false,false,3) from rfl)
    y [false] r
  have last : Go (machine true d) 1 (L 3 [false] (zero y r)) (leftTail (zero y r) 0) := rfl
  exact scan.plus last

theorem compositeM (n a : ℕ) :
    Go (machine true 8) (n-(a+1)+3)
      (outcome true 8 n (a+1)) (leftTail (zero (n-(a+1)+1) (one (a+1) [false])) 0) := by
  have first : Go (machine true 8) 1 (outcome true 8 n (a+1))
      (L 3 (one (n-(a+1)+1) [false]) (one (a+1) [false])) := rfl
  exact (first.plus (escape 8 _ _)).time (by omega)

theorem compositeF (n a : ℕ) :
    Go (machine true 2) (n-(a+1)+3)
      (outcome true 2 n (a+1)) (leftTail (zero (n-(a+1)) (one (a+2) [false])) 0) := by
  have first : Go (machine true 2) 2 (outcome true 2 n (a+1))
      (L 3 (one (n-(a+1)) [false]) (one (a+2) [false])) := rfl
  exact (first.plus (escape 2 _ _)).time (by omega)

theorem primeCycle (n : ℕ) :
    run (machine true 8) (view (outcome true 8 n 0)) 2=some (view (outcome true 8 n 0)) := by
  have g : Go (machine true 8) 2 (outcome true 8 n 0)
    (R 8 (one (n+1) [false]) [false,false]) := rfl
  rw [iterate_sound g]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  cases i with
  | negSucc j => rfl
  | ofNat j => rcases j with _|_|j <;> rfl

theorem primeIff (hn : 2≤n) :
    Repeats (machine true 8) (input n) ↔ n.Prime := by
  constructor
  · intro rep
    by_contra no
    obtain ⟨a,_,path⟩ := compositeResult true 8 hn no
    exact leftDistinct 8 _ (later path (iterate_sound (compositeM n a))) rep
  intro hp
  exact ⟨2,by decide,fromCycle (primeResult true 8 hp) (primeCycle n)⟩

theorem primePeriod (hn : 2≤n) {t : ℕ} (pos : 0<t) :
    Returns (machine true 8) (input n) t ↔ n.Prime ∧ 2∣t := by
  have cyc := primeCycle n
  constructor
  · intro ret
    have hp := (primeIff hn).mp ⟨t,pos,ret⟩
    refine ⟨hp,?_⟩
    have h := dividesReturn (primeResult true 8 hp) cyc (by decide) ret
    by_contra notEven
    rw [show t=t/2*2+1 by omega,run_add,multiples cyc (t/2),Option.bind_some] at h
    have impossible := congrArg Prod.fst (Option.some.inj h)
    exact absurd (show (1:Fin 10)=8 from impossible) (by decide)
  rintro ⟨p,a,e⟩
  rw [e,Nat.mul_comm]
  exact fromCycle (primeResult true 8 p) (multiples cyc a)

def rightTail (n i : ℕ) := R (k:=10) 2 (one (i+(n+1)) [false]) []

theorem rightRun (n i : ℕ) :
    Go (machine true 2) i (outcome true 2 n 0) (rightTail n i) := by
  induction i with
  | zero => rw [rightTail,Nat.zero_add];rfl
  | succ i ih =>
    have g : Go (machine true 2) 1 (rightTail n i) (rightTail n (i+1)) := by
      unfold rightTail
      rw [Nat.succ_add]
      rfl
    exact ih.plus g

theorem rightUnique (n : ℕ) (h : view (rightTail n i)=view (rightTail n j)) : i=j := by
  have ne (i j : ℕ) (e : view (rightTail n i)=view (rightTail n j)) (lt : i<j) : False := by
    let p := i+(n+1)
    have q := congrArg (fun z : Config 10 => z.2 (.negSucc p)) e
    change (one p [false])[p]?.getD false=(one (j+(n+1)) [false])[p]?.getD false at q
    have b : (one p [false])[p]?.getD false=true := by
      rw [q];exact (read_rep true _ _ _).mpr (Or.inl ⟨by unfold p;omega,rfl⟩)
    simp [one,read_rep] at b
  rcases lt_trichotomy i j with e|e|e
  · exact (ne i j h e).elim
  · exact e
  exact (ne j i h.symm e).elim

theorem forkDistinct (hn : 2≤n) : ¬Repeats (machine true 2) (input n) := by
  by_cases hp : n.Prime
  · apply noRepeat (primeResult true 2 hp)
    intro a b e
    rw [iterate_sound (rightRun n a),iterate_sound (rightRun n b)] at e
    exact rightUnique n (Option.some.inj e)
  obtain ⟨a,_,path⟩ := compositeResult true 2 hn hp
  exact leftDistinct 2 _ (later path (iterate_sound (compositeF n a)))

def Eventually (s : Fin 10) (P : Machine 10) (x : Config 10) : Prop :=
  ∃ t, ∀ i, ∃ y, run P x (t+i)=some y ∧ y.1=s

theorem fork (hn : 2≤n) :
    (Eventually 2 (machine true 2) (input n) ↔ n.Prime) ∧
    (Eventually 4 (machine true 2) (input n) ↔ ¬n.Prime) := by
  have disjoint : ¬(Eventually 2 (machine true 2) (input n) ∧
      Eventually 4 (machine true 2) (input n)) := by
    rintro ⟨⟨i,h⟩,⟨j,g⟩⟩
    obtain ⟨x,a,b⟩ := h j
    obtain ⟨y,c,d⟩ := g i
    rw [Nat.add_comm,a] at c
    obtain rfl := Option.some.inj c
    exact absurd (b.symm.trans d) (by decide)
  by_cases p : n.Prime
  · have g : Eventually 2 (machine true 2) (input n) :=
      ⟨clock n,fun i => ⟨_,later (primeResult true 2 p) (iterate_sound (rightRun n i)),rfl⟩⟩
    exact ⟨iff_of_true g p,iff_of_false (fun h => disjoint ⟨g,h⟩) (not_not.mpr p)⟩
  obtain ⟨a,_,path⟩ := compositeResult true 2 hn p
  have g := later path (iterate_sound (compositeF n a))
  have yes : Eventually 4 (machine true 2) (input n) :=
    ⟨_,fun i => ⟨_,later g (iterate_sound (leftRun 2 _ i)),rfl⟩⟩
  exact ⟨iff_of_false (fun h => disjoint ⟨h,yes⟩) p,iff_of_true yes p⟩

end TM17.TenCore
#print axioms TM17.TenCore.primePeriod
#print axioms TM17.TenCore.fork
#print axioms TM17.TenCore.forkDistinct
