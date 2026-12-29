import UseAll
import Exclude121
/-! Exact cutoff for preserving the given moves while retaining a hole. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 12000000
namespace FlipBound
open ZeroStart

theorem bits121 : checkReads [] [] 17 121=true := by decide +kernel
theorem no121 : ¬possible 16 121 := by
  rintro ⟨m,s,h,a⟩
  obtain ⟨q,_,c⟩ := toSeq m 121 17 (seed s) h bits121
  apply Cut16.exclude (q:=fun i => q (i+1)) (m:=m) _ a
  intro i lo hi
  exact c (i+1) (by omega) (by omega)

theorem use32 (m : Machine 16) (s : Fin 16) (h : follows m (seed s) 17 121=true) :
    ∀ u b, Used m (seed s) 121 u b := allUsed _ no121 m s h

theorem cutoff16 : IsGreatest {k : ℕ | possible 16 k} 120 := by
  refine ⟨lower16,?_⟩
  rintro k ⟨m,s,h,b⟩
  by_contra! bad
  exact no121 ⟨m,s,shorten m (seed s) 17 k 121 (by omega) h,b⟩

def inject16 {n : ℕ} (h : n<16) (x : Fin n) : Fin 16 := ⟨x.val,by omega⟩
def widen16 {n : ℕ} (h : n<16) (m : Machine n) : Machine 16 :=
  fun s b => if v : s.val<n then
    (m ⟨s.val,v⟩ b).map fun a => (a.1,a.2.1,inject16 h a.2.2)
  else none

theorem minimum121 {n : ℕ} (m : Machine n) (s : Fin n)
    (h : follows m (seed s) 17 121=true) : 16 ≤ n := by
  by_contra! lt
  obtain ⟨q,_,c⟩ := toSeq m 121 17 (seed s) h bits121
  have lift : Cut16.Consistent (widen16 lt m) (fun i => inject16 lt (q (i+1))) := by
    intro i lo hi
    change widen16 lt m (inject16 lt (q (i+1))) (readBit (i+1))=_
    simp [widen16,inject16,(q (i+1)).isLt,c (i+1) (by omega) (by omega),
      Cut16.writeBit,Cut16.direction]
  apply Cut16.exclude lift
  exact ⟨15,false,by simp [widen16,show ¬ (15:ℕ)<n by omega]⟩

theorem range16 (k : ℕ) (lo : 121≤k) (hi : k≤126) :
    IsLeast {n : ℕ | ∃ (m : Machine n) (s : Fin n),follows m (seed s) 17 k=true} 16 := by
  refine ⟨⟨total16,0,shorten _ _ _ _ _ hi prefix126⟩,?_⟩
  rintro n ⟨m,s,h⟩
  exact minimum121 m s (shorten _ _ _ _ _ lo h)

theorem range17 (k : ℕ) (lo : 121≤k) (hi : k≤173) :
    IsLeast {n : ℕ | possible n k} 17 := by
  refine ⟨⟨near17,6,shorten _ _ _ _ _ hi prefix173,11,true,rfl⟩,?_⟩
  rintro n ⟨m,s,h,b⟩
  have short := shorten _ _ _ _ _ lo h
  have low := minimum121 m s short
  by_contra! lt
  have eq : n=16 := by omega
  subst n
  exact no121 ⟨m,s,short,b⟩
end FlipBound
#print axioms FlipBound.cutoff16
#print axioms FlipBound.use32
#print axioms FlipBound.range16
#print axioms FlipBound.range17
