import TenCore
/-! Exit N closes a genuine cycle for every nonprime.
The maximal proper divisor is retested directly. Removing both N
instructions in an auxiliary table certifies that this is a first return. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace TM17.TenCore
open Orbit Split ColorCore
namespace Composite
abbrev P := machine false 9
def cut : Machine 10 := fun s => if s=9 then (none,none) else P s

theorem thin : OnePass.Thin (color false) (tags 9) cut := by constructor <;> rfl

variable {n a i j t u d : ℕ} {x y : Config 10}

theorem liftStep (h : step cut x=some y) : step P x=some y := by
  by_cases eq : x.1=9
  · have dead : step cut x=none := by unfold step cut;rw [ite_eq_left eq];split <;> rfl
    rw [dead] at h
    contradiction
  unfold step cut at h
  rw [ite_eq_right eq] at h
  exact h

theorem liftRun (h : run cut x t=some y) : run P x t=some y := by
  induction t generalizing y with
  | zero => exact h
  | succ t ih =>
    change (run cut x t).bind _=some y at h
    obtain ⟨z,g,b⟩ := Option.bind_eq_some_iff.mp h
    exact later (ih g) (show run P z 1=some y from liftStep b)

def back (n a : ℕ) := R (k:=10) 1
  (zero 2 (one (n-(a+1)) [false])) (one a [false])

theorem toBack (n a : ℕ) :
    Go P 1 (outcome false 9 n (a+1)) (back n a) := rfl

def reloadTime (n a : ℕ) := a+OnePass.cost (a+1) (n-(a+1)-2)+1

theorem reset (m : Marker n (a+1)) :
    Go cut (reloadTime n a) (back n a) (outcome false 9 n (a+1)) := by
  have small := m.proper
  let t := n-(a+1)-2
  have e : t+2=n-(a+1) := by unfold t;omega
  have rem : t%(a+1+1)=a+1 := by
    apply (hit (a+1) t).mp
    rw [show a+1+t+2=n by omega]
    exact m.divisor
  have prefix' : Go cut a (back n a)
      (trial (color false) (tags 9) (a+1) t [] []) := by
    have scan := Go.sweepR (show act cut 1 true=some (false,true,1) from rfl)
      a (zero 2 (one (n-(a+1)) [false])) [false]
    unfold zero at scan
    rw [rep_add] at scan
    unfold back
    rw [←e] at scan ⊢
    exact scan
  have test' := OnePass.runToK thin (a+1) t [] []
  rw [rem,Nat.sub_self] at test'
  have last : Go cut 1 (OnePass.probe (color false) (tags 9) (a+1) 0 t [] [])
      (outcome false 9 n (a+1)) := by
    unfold outcome ColorCore.gate
    rw [←e]
    rfl
  exact (prefix'.plus test').plus last

def period (n : ℕ) := mark n + OnePass.cost (mark n) (n-mark n-2) + 1

theorem positive (n : ℕ) : 0<period n := by unfold period;omega

theorem periodEq (h : mark n=a+1) : period n=1+reloadTime n a := by
  unfold period reloadTime
  rw [h]
  omega

theorem cycle (h : mark n=a+1) (m : Marker n (a+1)) :
    run P (view (outcome false 9 n (a+1))) (period n)=
      some (view (outcome false 9 n (a+1))) := by
  rw [periodEq h]
  exact later (iterate_sound (toBack n a)) (liftRun (iterate_sound (reset m)))

theorem firstReturn (h : mark n=a+1) (m : Marker n (a+1)) (pos : 0<d)
    (short : d<period n) :
    run P (view (outcome false 9 n (a+1))) d ≠
      some (view (outcome false 9 n (a+1))) := by
  obtain ⟨v,rfl⟩ : ∃ v,d=1+v := ⟨d-1,by omega⟩
  intro g
  rw [run_add,iterate_sound (toBack n a),Option.bind_some] at g
  rw [periodEq h] at short
  have path := iterate_sound (reset m)
  rw [show reloadTime n a=v+(1+(reloadTime n a-v-1)) by omega,run_add] at path
  obtain ⟨z,q,tail⟩ := Option.bind_eq_some_iff.mp path
  have same := liftRun q
  rw [g] at same
  obtain rfl := Option.some.inj same
  rw [run_add] at tail
  contradiction

theorem best (path : run P x i=some y) (cyc : run P y j=some y)
    (pos : 0<j) (first : ∀ u, 0<u → u<j → run P y u≠some y) :
    Returns P x d ↔ j∣d := by
  constructor
  · intro ret
    have g := dividesReturn path cyc pos ret
    have div := Nat.mod_add_div d j
    have split : d=d/j*j+d%j := by rw [Nat.mul_comm];omega
    rw [split,run_add,multiples cyc,Option.bind_some] at g
    apply Nat.dvd_of_mod_eq_zero
    by_contra! bad
    exact first _ (by omega) (Nat.mod_lt d pos) g
  rintro ⟨v,e⟩
  rw [e,Nat.mul_comm]
  exact fromCycle path (multiples cyc v)

def rightTail (n i : ℕ) := R (k:=10) 9 (zero (i+1) (one n [false])) []

theorem rightRun (n i : ℕ) :
    Go P i (outcome false 9 n 0) (rightTail n i) := by
  induction i with
  | zero => rfl
  | succ i ih =>
    have g : Go P 1 (rightTail n i) (rightTail n (i+1)) := rfl
    exact ih.plus g

theorem rightUnique (hn : 2≤n) (h : view (rightTail n i)=view (rightTail n j)) : i=j := by
  have ne (i j : ℕ) (e : view (rightTail n i)=view (rightTail n j)) (lt : i<j) : False := by
    have q := congrArg (fun z : Config 10 => z.2 (.negSucc (i+1))) e
    change (zero (i+1) (one n [false]))[i+1]?.getD false=
      (zero (j+1) (one n [false]))[i+1]?.getD false at q
    have b : (zero (j+1) (one n [false]))[i+1]?.getD false=true := by
      rw [←q,zero,read_rep]
      exact Or.inr ⟨le_rfl,(read_rep true n _ _).mpr (Or.inl ⟨by omega,rfl⟩)⟩
    rw [zero,read_rep] at b
    rcases b with ⟨_,bad⟩|⟨bad,_⟩
    · contradiction
    omega
  rcases lt_trichotomy i j with e|e|e
  · exact (ne i j h e).elim
  · exact e
  exact (ne j i h.symm e).elim

theorem noPrimeCycle (hp : n.Prime) : ¬Repeats P (input n) := by
  apply noRepeat (primeResult false 9 hp)
  intro a b eq
  rw [iterate_sound (rightRun n a),iterate_sound (rightRun n b)] at eq
  exact rightUnique hp.two_le (Option.some.inj eq)

theorem periodIff (hn : 2≤n) (pos : 0<d) :
    Returns P (input n) d ↔ ¬n.Prime ∧ period n∣d := by
  by_cases p : n.Prime
  · exact iff_of_false (fun h => noPrimeCycle p ⟨d,pos,h⟩) (fun a => a.1 p)
  obtain ⟨m,path⟩ := result false 9 hn
  have ne : mark n≠0 := fun z => p (m.zero.mp z)
  obtain ⟨a,e⟩ : ∃ a,mark n=a+1 := ⟨mark n-1,by omega⟩
  rw [e] at m path
  rw [best path (cycle e m) (positive n) (fun _ x y => firstReturn e m x y)]
  exact ⟨fun h => ⟨p,h⟩,And.right⟩

theorem compositeIff (hn : 2≤n) : Repeats P (input n) ↔ ¬n.Prime := by
  constructor
  · rintro ⟨d,pos,r⟩
    exact ((periodIff hn pos).mp r).1
  intro h
  exact ⟨_,positive n,(periodIff hn (positive n)).mpr ⟨h,dvd_refl _⟩⟩

end Composite
end TM17.TenCore
#print axioms TM17.TenCore.Composite.reset
#print axioms TM17.TenCore.Composite.firstReturn
#print axioms TM17.TenCore.Composite.periodIff
#print axioms TM17.TenCore.Composite.compositeIff
