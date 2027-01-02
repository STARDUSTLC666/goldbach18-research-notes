import Limit106
import Peak106
/-! Compare the *restricted* problem with the official halt and time
conditions. The additional Control hypothesis is NOT a site requirement. -/
set_option autoImplicit false
set_option maxHeartbeats 20000000
namespace R106.Flow
open ZeroStart
def Site (m : Machine) (s : Q) :=
  let halt := Stops (Infer105.step m) (s,Infer105.zero)
  ((∃ t, halt t) ↔ (∃ n, BadEven n)) ∧
  (∀ t, halt t → ∃ n, BadEven n ∧ n≤2*t+4)

theorem beyond {n : ℕ} (h : BadEven n) : 34<n := by
  obtain ⟨lo,⟨k,e⟩,bad⟩ := h
  by_contra! no
  have small : ∀ i : Fin 16, ∃ p : Fin 35, p.val.Prime ∧ (4+2*i.val-p.val).Prime ∧
      p.val≤4+2*i.val := by decide +kernel
  obtain ⟨p,a,b,c⟩ := small ⟨k-2,by omega⟩
  change p.val ≤ 4+2*(k-2) at c
  change (4+2*(k-2)-p.val).Prime at b
  exact bad _ _ a b (by omega)

theorem sharpBound :
    (∀ m : Machine, Control m → ∀ s t,
      Stops (Infer105.step m) (s,Infer105.zero) t → t≤15) ∧
    (∃ m : Machine, Nonempty (Control m) ∧
      Stops (Infer105.step m) (0,Infer105.zero) 15) := by
  obtain ⟨⟨a,_⟩,h⟩ := peak
  exact ⟨fun _ => bound,peakTable,⟨a⟩,h⟩

theorem criterion {m : Machine} (h : Control m) (s : Q) :
    Site m s ↔ (∀ t, ¬Stops (Infer105.step m) (s,Infer105.zero) t) ∧ ∀ n, ¬BadEven n := by
  constructor
  · rintro ⟨eq,clock⟩
    have no (t : ℕ) (hit : Stops (Infer105.step m) (s,Infer105.zero) t) : False := by
      obtain ⟨n,b,k⟩ := clock _ hit
      have := bound h s t hit
      have := beyond b
      omega
    refine ⟨no,fun n b => ?_⟩
    obtain ⟨t,r⟩ := eq.mpr ⟨n,b⟩
    exact no t r
  · rintro ⟨no,all⟩
    exact ⟨⟨fun ⟨t,r⟩ => (no t r).elim,fun ⟨n,b⟩ => (all n b).elim⟩,fun t r => (no t r).elim⟩

abbrev Row := Action × Action
def readRows (w : Q → Row) : Machine := fun s b => if b then (w s).2 else (w s).1

theorem restricted :
    (∃ w : Q → Row, Nonempty (Control (readRows w)) ∧ Site (readRows w) 0) ↔
      ∀ n, ¬BadEven n := by
  constructor
  · rintro ⟨w,⟨a⟩,h⟩
    exact ((criterion a _).mp h).2
  intro g
  let m := candidate false false false
  have a : Plays m input := (two m).mpr (.inl rfl)
  obtain ⟨b,_⟩ := (show Plays m input from a)
  refine ⟨fun i => (m i false,m i true),?_⟩
  have e : readRows (fun i => (m i false,m i true))=m := by funext s r; cases r <;> rfl
  rw [e]
  refine ⟨⟨b⟩,(criterion b _).mpr ⟨?_,g⟩⟩
  intro t hit
  exact absurd ((Pair106.obstruction a _ _).mp hit).1 (by decide)
end R106.Flow
#print axioms R106.Flow.sharpBound
#print axioms R106.Flow.criterion
#print axioms R106.Flow.restricted
