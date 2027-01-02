import Prefix107
/-! Structured tests on the finite transition graphs. Here the letters
of a test select table columns. They need not come from a tape. -/
set_option autoImplicit false
set_option maxRecDepth 24000
set_option maxHeartbeats 38000000
namespace Shape107
open ZeroStart
def experiment (m : Table) (s : S) : List Bool → List (Bool × Bool)
  | [] => []
  | b::bs => match m s b with
    | none => []
    | some (w,d,q) => (w,d)::experiment m q bs

theorem invariant {m : Table} {e : S → S} {v : ℕ}
    (a : arc v e m) (s : S) (w : List Bool) :
    experiment m (e s) w=experiment (model v) s w := by
  induction w generalizing s with
  | nil => rfl
  | cons b bs ih =>
    rw [experiment,experiment,a s b,model]
    cases op v s b with
    | mk x u =>
      obtain ⟨d,q⟩ := u
      exact congrArg (List.cons (x,d)) (ih q)

def columns : List (List Bool) :=
  [[false,false,true,false,false,false,true,false,true,false],
   [true,true,true,true,false,false,true,false,true,true],
   [true,false,false,false,false,true,true,false,true,false]]
def signature (m : Table) (s : S) := columns.map (experiment m s)
theorem separates : ∀ v w : Fin 9, signature (model v) 0=signature (model w) 0 → v=w := by
  decide +kernel

theorem unique {m : Table} {s : S} {v w : Fin 9}
    (h : Same m s v) (g : Same m s w) : v=w := by
  have key : ∀ k : Fin 9, Same m s k → signature m s=signature (model k) 0 := by
    rintro k ⟨e,_,rfl,a⟩
    unfold signature
    exact congrArg (fun f => columns.map f) (funext (invariant a 0))
  exact separates _ _ ((key _ h).symm.trans (key _ g))

theorem own (v : ℕ) : Same (model v) 0 v :=
  ⟨id,Function.bijective_id,rfl,fun _ _ => rfl⟩

theorem nine (m : Table) (s : S) :
    plays m s 230 ↔ ∃! v : Fin 9, Same m s v := by
  rw [prefix230]
  exact ⟨fun ⟨v,h⟩ => ⟨v,h,fun _ g => unique g h⟩,fun h => h.exists⟩

theorem eight (m : Table) (s : S) :
    plays m s 231 ↔ ∃! v : Fin 8, Same m s v := by
  rw [prefix231]
  refine ⟨?_,fun h => h.exists⟩
  rintro ⟨v,h⟩
  refine ⟨v,h,fun w g => ?_⟩
  have hw := congrArg Fin.val (unique (v:=w.castSucc) (w:=v.castSucc) g h)
  exact Fin.ext hw

theorem sharp : plays (model 8) 0 230 ∧ ¬plays (model 8) 0 231 :=
  ⟨(tests 8).1,fun h => absurd ((tests 8).2.mp h) (by decide)⟩

theorem total {m : Table} {s : S} (h : plays m s 230) (q : S) (b : Bool) : m q b≠none := by
  obtain ⟨_,e,f,_,a⟩ := list230 h
  obtain ⟨r,rfl⟩ := f.2 q
  rw [a];simp

end Shape107
#print axioms Shape107.eight
#print axioms Shape107.nine
#print axioms Shape107.sharp
#print axioms Shape107.total
