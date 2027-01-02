import Twin106
import Blank106
/-! A trace recognizer for two one-row machines. All results here are
about the given input row; a blank input does not supply that row. -/
set_option autoImplicit false
set_option maxHeartbeats 10000000
set_option maxRecDepth 25000
namespace Pair106
open ZeroStart Infer105 Infer105.Rows
def data (n : ℕ) : Frame := (0,fun i => decide (i=(n:ℤ)-4 ∨ i=(n:ℤ)-2))

theorem dataEq (n : ℕ) (hn : 4≤n) : data n=frame (launch n) := by
  refine Prod.ext rfl ?_
  have h := congrArg Prod.snd (TM104.Switch.geometry .small n hn)
  exact h

theorem ident (m : Table) : R106.Plays m R106.input ↔ ∃ b, m=member b := by
  rw [R106.two]
  simp only [agrees,Bool.exists_bool]

theorem terminal (n : ℕ) (hn : 4≤n) :
    ∃ (b : Bool) (z : Zipper TM104.Switch.S) (t : ℕ),
      TM104.Switch.Answer n b z ∧ n≤t+3 ∧ (b=true ↔ HasPair n) ∧
      ∀ m : Table, R106.Plays m R106.input →
        iter (step m) (data n) t=some (frame (castZip 32 z)) ∧
        (if b then Ray m (frame (castZip 32 z)) else step m (frame (castZip 32 z))=none) := by
  obtain ⟨b,z,t,a,d,e,p⟩ := both n hn
  refine ⟨b,z,t,a,d,e,?_⟩
  intro m h
  obtain ⟨c,rfl⟩ := (ident m).mp h
  refine ⟨by rw [dataEq n hn,runs,p];rfl,?_⟩
  cases b with
  | false =>
    obtain ⟨_,rfl⟩ : ¬HasPair n ∧ z=TM104.Switch.exhausted n := a
    rw [next];rfl
  | true =>
    obtain ⟨u,v,_,rfl⟩ : ∃ u v, TM104.Switch.best n u v ∧ z=TM104.Switch.printed u v := a
    exact rayOK (by rfl)

theorem oneRow {m : Table} (h : R106.Plays m R106.input) (n : ℕ) (hn : 4≤n) :
    ((∃ t, Stops (step m) (data n) t) ↔ ¬HasPair n) ∧
    (∀ t, Stops (step m) (data n) t → n≤t+3) := by
  obtain ⟨b,z,t,_,d,e,p⟩ := terminal n hn
  obtain ⟨r,f⟩ := p m h
  refine ⟨?_,fun _ k => by have := (stop_split r k).1;omega⟩
  cases b with
  | false =>
    exact ⟨fun _ g => by have := e.mpr g;contradiction,fun _ => ⟨t,_,r,f⟩⟩
  | true =>
    constructor
    · rintro ⟨k,g⟩
      exact (forever f _ (stop_split r g).2).elim
    · exact fun no => (no (e.mp rfl)).elim

theorem blankTwin :
    (∃ x : Frame, iter (step alt) (6,zero) 4=some x ∧ x.1=1 ∧ x.2 (-1)=true ∧ x.2 0=true) ∧
    ∃ y : Frame, iter (step alt) (6,zero) 6=some y ∧ y.1=0 ∧ Ray alt y := by
  rw [←seedEq,runs,runs]
  exact ⟨⟨_,rfl,rfl,rfl,rfl⟩,_,rfl,rfl,rayOK (by rfl)⟩

theorem obstruction {m : Table} (h : R106.Plays m R106.input) (s : Fin 16) (t : ℕ) :
    Stops (step m) (s,zero) t ↔ (s=13 ∧ t=0) := by
  obtain ⟨b,rfl⟩ := (ident m).mp h
  rw [agrees,blank]
  simp
end Pair106
#print axioms Pair106.terminal
#print axioms Pair106.oneRow
#print axioms Pair106.blankTwin
#print axioms Pair106.obstruction
