import Orbit68
/-! The #14508 completion in the coordinate conventions of the
17-state challenge. Swap A and D, keeping N and M unchanged. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Boot12
open Up

def table : Machine 17
  | 0 => (some (false,true,13),some (false,false,2))
  | 1 => (some (false,true,11),some (false,false,1))
  | 2 => (some (true,false,4),some (true,true,12))
  | 3 => (some (true,false,9),some (true,false,3))
  | 4 => (some (false,false,1),some (false,false,4))
  | 5 => (some (true,true,11),some (false,false,5))
  | 6 => (some (true,true,6),some (false,true,7))
  | 7 => (some (true,true,8),some (true,true,7))
  | 8 => (some (false,false,3),some (false,false,10))
  | 9 => (some (true,false,13),some (true,true,2))
  | 10 => (some (true,false,5),some (true,false,10))
  | 11 => (some (false,true,6),some (true,false,1))
  | 12 => (none,some (false,true,0))
  | 13 => (some (true,true,14),some (false,true,2))
  | 14 => (some (true,false,15),some (true,false,16))
  | 15 => (some (true,false,8),some (true,false,15))
  | _ => (some (false,true,13),some (true,false,16))

def swapAD (s : Fin 17) : Fin 17 := if s=0 then 3 else if s=3 then 0 else s

def shift (x : Config 17) : Config 17 := (swapAD x.1,x.2)

theorem conjugate : ∀ (s : Fin 17) (b : Bool),
    act table (swapAD s) b=(act machine s b).map (fun m => (m.1,m.2.1,swapAD m.2.2)) :=
  by decide +kernel

lemma involution (x : Config 17) : shift (shift x)=x := by
  have h : ∀ s : Fin 17,swapAD (swapAD s)=s := by decide +kernel
  exact Prod.ext (h x.1) rfl

lemma step_shift (x : Config 17) : step table (shift x)=(step machine x).map shift := by
  unfold step
  change (act table (swapAD x.1) (x.2 0)).map _=((act machine x.1 (x.2 0)).map _).map shift
  rw [conjugate]
  cases act machine x.1 (x.2 0) with
  | none => rfl
  | some v => rcases v with ⟨w,d,t⟩;rfl

theorem run_shift (x : Config 17) (n : ℕ) :
    run table (shift x) n=(run machine x n).map shift := by
  induction n with
  | zero => rfl
  | succ n ih =>
    change (run table (shift x) n).bind _=((run machine x n).bind _).map _
    rw [ih]
    cases run machine x n with
    | none => rfl
    | some y => exact step_shift y

lemma path (x y : Config 17) (n : ℕ) :
    run table (shift x) n=some (shift y) ↔ run machine x n=some y := by
  rw [run_shift]
  constructor
  · intro h
    obtain ⟨u,p,eq⟩ := Option.map_eq_some_iff.mp h
    rw [←involution u,eq,involution] at p
    exact p
  · intro h;rw [h];rfl

lemma reach (x y : Config 17) :
    reaches table (shift x) (shift y) ↔ reaches machine x y := by
  exact exists_congr fun t => and_congr_right fun _ => path x y t

theorem boot : run table (blank 0) 12=some (pair 13 2 2) :=
  (path (blank 3) (pair 13 2 2) 12).mpr Up.boot

theorem unit (q : ℕ) : run table (pair 13 1 q) 2=some (output 12 (q+1)) :=
  two_step (m:=2) rfl rfl q

theorem halt (n : ℕ) : step table (output 12 n)=none := output_halt rfl n

theorem primePairs {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches table (pair 13 p q) (pair 13 (p+q) 2) :=
  (reach (pair 13 p q) (pair 13 (p+q) 2)).mpr (allPairs hp hq)

theorem evenCycle {p : ℕ} (hp : 4 ≤ p) (even : 2 ∣ p) (q : ℕ) :
    reaches table (pair 13 p q) (pair 13 p q) ∧
    ¬reaches table (pair 13 p q) (pair 13 (p-1) (q+1)) :=
  ⟨(reach (pair 13 p q) (pair 13 p q)).mpr (evenLoop hp even q).1,
    fun h => evenFailure hp even q ((reach (pair 13 p q) (pair 13 (p-1) (q+1))).mp h)⟩

theorem first (m q : ℕ) :
    First table (pair 13 (2*m+4) q) (4*m*m+26*m+26) := by
  obtain ⟨pos,r,early⟩ := firstReturn m q
  have same := path (pair 13 (2*m+4) q) (pair 13 (2*m+4) q)
  exact ⟨pos,(same _).mpr r,fun i a b h => early i a b ((same i).mp h)⟩

theorem fail : ¬pairRules table 13 := by
  intro g
  have h := (g 4 2 (by decide) (by decide)).2 (by decide)
  exact (evenCycle (p:=4) (by decide) (by decide) 2).2 h

theorem failSpec : ¬Spec table 0 13 12 := fun h => fail h.rules

theorem at33 : run table (blank 0) 33=some (pair 13 4 2) :=
  (path (blank 3) (pair 13 4 2) 33).mpr Up.at33

theorem forever (n : ℕ) : ∃ y, run table (blank 0) n=some y := by
  obtain ⟨y,h⟩ := Up.forever n
  exact ⟨shift y,(path (blank 3) y n).mpr h⟩

theorem equalTimes (i j : ℕ) (h : i<j) :
    run table (blank 0) i=run table (blank 0) j ↔ 33≤i ∧ 26 ∣ j-i := by
  change run table (shift (blank 3)) i=run table (shift (blank 3)) j ↔ _
  rw [run_shift,run_shift,←Up.equalTimes i j h]
  constructor
  · intro eq
    have a := congrArg (Option.map shift) eq
    have recover (x : Option (Config 17)) : (x.map shift).map shift=x := by
      cases x with
      | none => rfl
      | some v => exact congrArg some (involution v)
    rwa [recover,recover] at a
  · intro eq;rw [eq]

end TM17.Boot12
#print axioms TM17.Boot12.conjugate
#print axioms TM17.Boot12.boot
#print axioms TM17.Boot12.unit
#print axioms TM17.Boot12.halt
#print axioms TM17.Boot12.primePairs
#print axioms TM17.Boot12.evenCycle
#print axioms TM17.Boot12.first
#print axioms TM17.Boot12.failSpec
#print axioms TM17.Boot12.at33
#print axioms TM17.Boot12.forever
#print axioms TM17.Boot12.equalTimes
