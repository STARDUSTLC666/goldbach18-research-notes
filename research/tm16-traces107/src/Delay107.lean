import Phase107
/-! Delete the two neutral motions for every bad row, with no
assumption on the number of bad rows. -/
set_option autoImplicit false
set_option maxHeartbeats 22000000
namespace Shape107
open QuickStream ZeroStart

instance decideAlarm (x : X) : Decidable (alarm x) := by unfold alarm;infer_instance
def offset (i : ℕ) := if alarm (trace i) then i+2 else i
def sync : ℕ → ℕ
  | 0 => 0
  | j+1 => offset (sync j)+1
def index (j : ℕ) := offset (sync j)
def count : ℕ → ℕ
  | 0 => 0
  | j+1 => count j + if alarm (trace (sync j)) then 1 else 0

theorem tickSync (j : ℕ) : sync (j+1)=index j+1 := rfl
theorem ahead (j : ℕ) : sync j ≤ index j := by unfold index offset;split <;> omega
theorem inc : StrictMono sync := strictMono_nat_of_lt_succ fun j => by
  rw [tickSync];have := ahead j;omega
theorem incIndex : StrictMono index := strictMono_nat_of_lt_succ fun j => by
  have e := ahead (j+1);rw [tickSync] at e;omega

theorem delay (j : ℕ) : sync j=j+2*count j := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [tickSync,index,offset,count]
    split_ifs <;> omega

theorem locate (i : ℕ) : ∃ j, sync j ≤ i ∧ i < sync (j+1) := by
  have go (j : ℕ) (h : i < sync (j+1)) : ∃ k, sync k ≤ i ∧ i < sync (k+1) := by
    induction j with
    | zero => exact ⟨0,Nat.zero_le _,h⟩
    | succ j ih =>
      by_cases g : i < sync (j+1)
      · exact ih g
      exact ⟨j+1,by omega,h⟩
  exact go i (lt_of_lt_of_le (by omega : i < i+1) (inc.id_le _))

theorem neutral {i : ℕ} (a : alarm (trace i)) : ¬alarm (trace (i+2)) := by
  rw [(pulse a).2.2.2];exact fun h => absurd h.1 (by decide : (0 : S)≠12)

theorem hits {i : ℕ} (a : alarm (trace i)) : ∃! j, sync j=i := by
  obtain ⟨j,h,l⟩ := locate i
  suffices sync j=i from ⟨j,this,fun _ k => inc.injective (k.trans this.symm)⟩
  rw [tickSync,index,offset] at l
  split at l
  next p =>
    by_contra g
    rcases (show i=sync j+1 ∨ i=sync j+2 by omega) with e|e
    · rw [e] at a;exact (pulse p).2.2.1 a
    · rw [e] at a;exact neutral p a
  next => omega

theorem removed (i : ℕ) : (¬ ∃ j, index j=i) ↔
    alarm (trace i) ∨ ∃ k, i=k+1 ∧ alarm (trace k) := by
  constructor
  · intro h
    obtain ⟨j,g,l⟩ := locate i
    have ne : index j≠i := fun e => h ⟨j,e⟩
    rw [tickSync] at l
    unfold index offset at l ne
    split_ifs at l ne
    next a =>
      rcases (show i=sync j ∨ i=sync j+1 by omega) with e|e
      · exact Or.inl (e.symm ▸ a)
      · exact Or.inr ⟨_,e,a⟩
    next => omega
  · rintro a ⟨j,rfl⟩
    rcases a with g|⟨k,h,g⟩
    · unfold index offset at g
      split at g
      next p => exact neutral p g
      next p => exact p g
    · obtain ⟨l,e,_⟩ := hits g
      have a : index l=k+2 := by rw [index,offset,e,ite_eq_left g]
      have b : l≤j := by
        by_contra z
        have v := inc.monotone (show j+1≤l by omega)
        rw [tickSync] at v;omega
      have := incIndex.monotone b;omega

theorem fastStep {v : V} (g : 2≤v.val) (j : ℕ) :
    aligns v (trace (sync j)) (atTime v j) ∧
    aligns v (trace (index j)) (atTime v j) ∧
    emit v j=emit 0 (index j) := by
  have advance (k : ℕ) (h : aligns v (trace (sync k)) (atTime v k)) :
      aligns v (trace (index k)) (atTime v k) ∧ ¬ alarm (trace (index k)) := by
    unfold index offset
    split
    next a => exact (originA g h a).2.2
    next a => exact ⟨h,a⟩
  have a : aligns v (trace (sync j)) (atTime v j) := by
    induction j with
    | zero => exact initial _
    | succ j ih =>
      obtain ⟨e,p⟩ := advance j ih
      rw [tickSync,trace_succ,time_succ]
      exact (next e p).2
  obtain ⟨e,p⟩ := advance j a
  rw [emits]
  exact ⟨a,e,(next e p).1.symm⟩

theorem sameFast {v w : V} (a : 2≤v.val) (b : 2≤w.val) : AllAgree v w :=
  fun i => (fastStep a i).2.2.trans (fastStep b i).2.2.symm

def tag (v : V) := min v.val 2

theorem classes (v w : V) : AllAgree v w ↔ tag v=tag w ∨ GB := by
  constructor
  · intro h
    by_cases z : GB
    · exact Or.inr z
    left
    obtain ⟨t,f,p⟩ := first z
    have signature (u : V) :
        (if emit u t=(true,false) then 2 else if emit u (t+1)=(true,true) then 1 else 0) =
          tag u := by
      by_cases a : u=0
      · subst u;rw [(pulse p).1,(pulse p).2.1];decide
      by_cases b : u=1
      · subst u;rw [(changed f p).1,(changed f p).2];decide
      have n0 : u.val≠0 := fun k => a (Fin.ext k)
      have n1 : u.val≠1 := fun k => b (Fin.ext k)
      have r : 2≤u.val := by omega
      rw [(originA r (untilReport u _ f) p).2.1,ite_eq_left rfl]
      unfold tag;omega
    rw [←signature v,←signature w,h,h]
  · rintro (h|g)
    · unfold tag at h
      by_cases e : v=w
      · exact fun _ => by rw [e]
      have ne : v.val≠w.val := fun k => e (Fin.ext k)
      exact sameFast (by omega) (by omega)
    · exact fun i => ((allIf g v) i).symm.trans (allIf g w i)
end Shape107
#print axioms Shape107.delay
#print axioms Shape107.removed
#print axioms Shape107.fastStep
#print axioms Shape107.classes
