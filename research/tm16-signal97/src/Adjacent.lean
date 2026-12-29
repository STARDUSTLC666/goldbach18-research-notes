import StateSignal
import Slots
/-! Any consecutive pair of control states that is ever seen is
already seen by the first 190 moves. Compare the lag-two state test. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Local16
open Bound16

theorem advance {t : ℕ} {x : Config 16} (e : path16 t=some x) (j : Fin 16) :
    InState (t+1) j ↔ (act quotient16 x.1 (x.2 0)).map (fun u => u.2.2)=some j := by
  change (∃ y, (path16 t).bind (step quotient16)=some y ∧ y.1=j) ↔ _
  rw [e,Option.bind_some]
  change (∃ y : Config 16, Option.map _ (act quotient16 x.1 (x.2 0))=some y ∧ y.1=j) ↔ _
  cases a : act quotient16 x.1 (x.2 0) with
  | none => simp
  | some u => simp

theorem earlyPair {i j : Fin 16} {t : ℕ} (x : InState t i) (y : InState (t+1) j) :
    ∃ k, k < 190 ∧ InState k i ∧ InState (k+1) j := by
  obtain ⟨a,e,rfl⟩ := x
  obtain ⟨k,l,b,f,s,w⟩ := visited a.1 (a.2 0)
  refine ⟨k,l,⟨b,f,s⟩,(advance f j).mpr ?_⟩
  rw [s,w]
  exact (advance e j).mp y

def Seen (r : Fin 16 → Fin 16 → Prop) (t : ℕ) :=
  ∃ i j, InState t i ∧ InState (t+1) j ∧ r i j

theorem noEarlyPairTest (r : Fin 16 → Fin 16 → Prop)
    (sound : ∀ t, Seen r t → ∃ n, Bad n ∧ n ≤ 2*t+4) :
    ¬∃ t, Seen r t := by
  rintro ⟨_,i,j,u,v,h⟩
  obtain ⟨k,l,a,b⟩ := earlyPair u v
  obtain ⟨n,c,w⟩ := sound k ⟨i,j,a,b,h⟩
  exact finite (by omega) c

theorem shortIff :
    (∃ r : Fin 16 → Fin 16 → Prop, ((∃ t, Seen r t) ↔ ∃ n, Bad n) ∧
      (∀ t, Seen r t → ∃ n, Bad n ∧ n ≤ 2*t+4)) ↔ ¬ ∃ n, Bad n := by
  constructor
  · rintro ⟨r,e,h⟩ b
    exact noEarlyPairTest r h (e.mpr b)
  · intro h
    have empty : ¬ ∃ t, Seen (fun _ _ => False) t := by rintro ⟨_,_,_,_,_,f⟩;exact f
    exact ⟨fun _ _ => False,iff_of_false empty h,fun t e => (empty ⟨t,e⟩).elim⟩

end TM17.Local16
#print axioms TM17.Local16.earlyPair
#print axioms TM17.Local16.shortIff
