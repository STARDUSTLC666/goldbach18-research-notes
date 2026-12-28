import Grow64
/-! Two sets of two recurrent states. For the KL circuit all tapes at K
or L are safe. For the KM circuit all tapes at K or M are safe. -/
set_option autoImplicit false
set_option maxHeartbeats 480000
set_option maxRecDepth 14000
namespace Goldbach18.Circuit66
open Cross49 Patch60 Masks61 Change62 RMask64

/-- d=false uses K,L. d=true uses K,M. b selects a return edge. -/
def core (d b : Bool) : Machine 18
  | 0 => (none,some (true,true,1))
  | 1 => (none,some (true,true,6))
  | 5 => (none,some (false,false,17))
  | 6 => (none,some (false,true,7))
  | 7 => (some (false,false,10),none)
  | 10 => (some (d,true,if d then 12 else if b then 11 else 10),some (true,false,11))
  | 11 => (some (if d then (false,true,5) else (true,true,10)),some (true,false,12))
  | 12 => (some (false,true,if d then (if b then 12 else 10) else 5),some (true,false,10))
  | 14 => (none,some (true,true,0))
  | 17 => (some (false,false,if d then 10 else 11),none)
  | _ => (none,none)

def side (d : Bool) : Fin 18 := if d then 12 else 11
def safe (d : Bool) (x : Tape 18) := x.s=10 ∨ x.s=side d

/-- If the left neighbour is 0, the four-step detour reads F1 and R0.
No condition is imposed on the rest of either tape half. -/
theorem progress (d b : Bool) (x : Tape 18) (h : safe d x) :
    ∃ t y, 1≤t ∧ t≤4 ∧ Go (core d b) t x y ∧ safe d y := by
  obtain ⟨s,l,a,r⟩ := x
  change s=10 ∨ s=side d at h
  cases d
  · rcases h with rfl|rfl
    · cases a
      · cases b
        · exact ⟨1,R 10 (false::l) r,by decide,by decide,rfl,.inl rfl⟩
        · exact ⟨1,R 11 (false::l) r,by decide,by decide,rfl,.inr rfl⟩
      exact ⟨1,L 11 l (true::r),by decide,by decide,rfl,.inr rfl⟩
    cases a
    · exact ⟨1,R 10 (true::l) r,by decide,by decide,rfl,.inl rfl⟩
    cases l with
    | nil => exact ⟨4,L 11 [] (false::false::r),by decide,by decide,rfl,.inr rfl⟩
    | cons x l =>
      cases x
      · exact ⟨4,L 11 l (false::false::r),by decide,by decide,rfl,.inr rfl⟩
      exact ⟨2,L 10 l (true::true::r),by decide,by decide,rfl,.inl rfl⟩
  rcases h with rfl|rfl
  · cases a
    · exact ⟨1,R 12 (true::l) r,by decide,by decide,rfl,.inr rfl⟩
    cases l with
    | nil => exact ⟨4,L 10 [] (false::false::r),by decide,by decide,rfl,.inl rfl⟩
    | cons x l =>
      cases x
      · exact ⟨4,L 10 l (false::false::r),by decide,by decide,rfl,.inl rfl⟩
      exact ⟨2,L 12 l (true::true::r),by decide,by decide,rfl,.inr rfl⟩
  cases a
  · cases b
    · exact ⟨1,R 10 (false::l) r,by decide,by decide,rfl,.inl rfl⟩
    exact ⟨1,R 12 (false::l) r,by decide,by decide,rfl,.inr rfl⟩
  exact ⟨1,L 10 l (true::r),by decide,by decide,rfl,.inl rfl⟩

theorem live (d b : Bool) (x : Tape 18) (h : safe d x) (m : ℕ) :
    ∃ t y, m≤t ∧ run (core d b) (view x) t=some (view y) ∧ safe d y := by
  induction m with
  | zero => exact ⟨0,x,Nat.zero_le _,rfl,h⟩
  | succ m ih =>
    obtain ⟨t,y,ht,e,hy⟩ := ih
    obtain ⟨u,z,p,_,g,hz⟩ := progress d b y hy
    refine ⟨t+u,z,by omega,?_,hz⟩
    rw [run_add,e]
    exact iterate_sound g

def beginAt := R (10 : Fin 18) [true,true,true] [false,false,true,true,true]

theorem entrance (d b : Bool) : run (core d b) (pair 14 3 2) 5=some (view beginAt) := by
  have t : snap (core d b) 14 3 2 5=some (canonical beginAt) := by
    cases d <;> cases b <;> decide +kernel
  rw [←view_trim]
  exact correct t

theorem reject {k : ℕ} {d b : Bool} {M : Machine k} {e : Fin 18 → Fin k} {z : Fin k}
    (h : Extends (core d b) M e) : ¬Valid M (e 14) z := by
  intro v
  obtain ⟨n,l,_,halt⟩ := upper v (p:=3) (q:=2) (by decide) (by decide) (.inr rfl)
  obtain ⟨t,y,ht,f,_⟩ := live d b beginAt (.inl rfl) n
  have a : run (core d b) (pair 14 3 2) (5+t)=some (view y) := by
    rw [run_add,entrance]
    exact f
  obtain ⟨j,i,_⟩ := after (v.stops l) halt (h.run a)
  omega

def pattern (d b : Bool) : Cube :=
  ⟨none,some (if d then 52 else if b then 47 else 43),some (if d then 23 else 44),
    some (if d then (if b then 51 else 43) else 23),some (if d then 41 else 45)⟩

theorem contained (d b : Bool) :
    Grow64.Contains (core d b) (machine (partialWord (fix .mid (pattern d b)))) := by
  cases d <;> cases b <;> decide +kernel

theorem exclude {w : Word} {z : Fin 18} (h : w ∈ space (plan .mid true true))
    (a : ((w 20=43 ∨ w 20=47) ∧ w 22=44 ∧ w 24=23 ∧ w 34=45) ∨
      (w 20=52 ∧ w 22=23 ∧ (w 24=43 ∨ w 24=51) ∧ w 34=41)) : ¬Valid (machine w) 14 z := by
  have u : ∃ d b, (mask (pattern d b) (row w)).testBit (w 34).val=true := by
    rcases a with ⟨t|t,i,j,r⟩|⟨t,i,j|j,r⟩
    · refine ⟨false,false,?_⟩
      rw [row,t,i,j,r]
      exact RMask64.atColumn (some 45) 45
    · refine ⟨false,true,?_⟩
      rw [row,t,i,j,r]
      exact RMask64.atColumn (some 45) 45
    · refine ⟨true,false,?_⟩
      rw [row,t,i,j,r]
      exact RMask64.atColumn (some 41) 41
    · refine ⟨true,true,?_⟩
      rw [row,t,i,j,r]
      exact RMask64.atColumn (some 41) 41
  obtain ⟨d,b,t⟩ := u
  exact reject (z:=z) (e:=id) (Grow64.transfer (covered (member h t)) (contained d b))

end Goldbach18.Circuit66
#print axioms Goldbach18.Circuit66.progress
#print axioms Goldbach18.Circuit66.live
#print axioms Goldbach18.Circuit66.entrance
#print axioms Goldbach18.Circuit66.reject
#print axioms Goldbach18.Circuit66.contained
#print axioms Goldbach18.Circuit66.exclude
