import Exclude201
import Prefix201
/-! A 16-state binary machine with a hole can agree on at most
200 writes and directions. The sharp 17-state witness is certified. -/
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace QuickCut
open ZeroStart
variable {n : ℕ}

def erase (m : Machine n) (u : Fin n) (b : Bool) : Machine n :=
  fun q c => if q=u ∧ c=b then none else m q c

def Used (m : Machine n) (x : Zipper (Fin n)) (k : ℕ) (u : Fin n) (b : Bool) :=
  ∃ t<k, ∃ y, iter (tick m) x t=some y ∧ y.state=u ∧ front y.fore=b

theorem usedOrErase (m : Machine n) (x : Zipper (Fin n)) (i k : ℕ)
    (u : Fin n) (b : Bool) (h : follows m x i k=true) :
    Used m x k u b ∨ follows (erase m u b) x i k=true := by
  induction k generalizing x i with
  | zero => exact Or.inr rfl
  | succ k ih =>
    by_cases e : x.state=u ∧ front x.fore=b
    · exact Or.inl ⟨0,by omega,x,rfl,e⟩
    have eq : erase m u b x.state (front x.fore)=m x.state (front x.fore) :=
      ite_eq_right e
    rw [follows] at h
    cases a : m x.state (front x.fore) with
    | none => simp [a] at h
    | some z =>
      obtain ⟨w,d,q⟩ := z
      simp only [a,Bool.and_eq_true] at h
      rcases ih _ _ h.2 with ⟨t,lt,y,r,s⟩|r
      · have step : iter (tick m) x 1=some (swing x.back x.fore (w,d,q)) := by
          change tick m x=_
          rw [tick,a]; rfl
        exact Or.inl ⟨1+t,by omega,y,followed step r,s⟩
      · right
        rw [follows,eq,a]
        simp only [Bool.and_eq_true]
        exact ⟨h.1,r⟩

theorem allUsed (k : ℕ) (impossible : ¬possible n k) (m : Machine n) (s : Fin n)
    (h : follows m (seed s) 16 k=true) (u : Fin n) (b : Bool) :
    Used m (seed s) k u b := by
  rcases usedOrErase _ _ _ _ u b h with hit|ok
  · exact hit
  · exact (impossible ⟨_,s,ok,u,b,by simp [erase]⟩).elim


theorem no201 : ¬ possible 16 201 := by
  rintro ⟨m,s,h,a⟩
  obtain ⟨q,_,c⟩ := toSeq m 201 16 (seed s) h bits201
  apply exclude (q:=q) (m:=m) (fun i lo hi => c i lo (by omega)) _ a
  have x := c 216 (by decide) (by decide)
  change m (q 216) false = some _ at x
  rw [x];rfl

theorem use32 (m : Machine 16) (s : Fin 16) (h : follows m (seed s) 16 201=true) :
    ∀ u b, Used m (seed s) 201 u b := allUsed _ no201 m s h

theorem cutoff : IsGreatest {k : ℕ | possible 16 k} 200 := by
  refine ⟨lower,?_⟩
  rintro k ⟨m,s,h,b⟩
  by_contra! bad
  exact no201 ⟨m,s,shorten m (seed s) 16 k 201 (by omega) h,b⟩

def inject16 {n : ℕ} (h : n<16) (x : Fin n) : Fin 16 := ⟨x.val,by omega⟩
def widen16 {n : ℕ} (h : n<16) (m : Machine n) : Machine 16 :=
  fun s b => if v : s.val<n then
    (m ⟨s.val,v⟩ b).map fun a => (a.1,a.2.1,inject16 h a.2.2)
  else none


theorem floor16 (m : Machine n) (s : Fin n)
    (h : follows m (seed s) 16 201=true) : 16 ≤ n := by
  by_contra! lt
  obtain ⟨q,_,c⟩ := toSeq m 201 16 (seed s) h bits201
  have lift : Consistent (widen16 lt m) (fun i => inject16 lt (q i)) := by
    intro i lo hi
    change widen16 lt m (inject16 lt (q i)) (readBit i)=_
    simp [widen16,inject16,(q i).isLt,c i lo (by omega)]
  apply exclude lift
  · have x := c 216 (by decide) (by decide)
    change m (q 216) false = some _ at x
    simp [widen16,inject16,(q 216).isLt,x]
  exact ⟨15,false,by simp [widen16,show ¬ (15:ℕ)<n by omega]⟩

theorem least :
    IsLeast {j : ℕ | ∃ (m : Machine j) (s : Fin j), follows m (seed s) 16 201=true} 16 ∧
    IsLeast {j : ℕ | possible j 201} 17 := by
  constructor
  · refine ⟨⟨quick,0,quick201⟩,?_⟩
    rintro _ ⟨m,s,h⟩
    exact floor16 m s h
  · refine ⟨⟨QuickStream.Gate17.rule,0,split201,16,false,rfl⟩,?_⟩
    rintro j ⟨m,s,h,a⟩
    have v := floor16 m s h
    by_contra! small
    obtain rfl : j=16 := by omega
    exact no201 ⟨m,s,h,a⟩

end QuickCut
#print axioms QuickCut.use32
#print axioms QuickCut.cutoff
#print axioms QuickCut.least
