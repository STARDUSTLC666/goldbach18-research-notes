import CascadeBlank
/-! All 34 read instructions are needed in the first 1288 moves
of the specified row-6 trajectory. -/
set_option autoImplicit false
set_option maxHeartbeats 30000000
set_option maxRecDepth 65536
namespace TM17.Cascade

def clock (s : Fin 17) (b : Bool) : ℕ :=
  let t : ℕ × ℕ := match s with
  | 0 => (7,6)
  | 1 => (19,0)
  | 2 => (128,73)
  | 3 => (126,30)
  | 4 => (1287,72)
  | 5 => (17,85)
  | 6 => (2,3)
  | 7 => (4,23)
  | 8 => (14,5)
  | 9 => (129,135)
  | 10 => (29,8)
  | 11 => (16,15)
  | 12 => (1,18)
  | 13 => (9,155)
  | 14 => (69,71)
  | 15 => (70,76)
  | _ => (31,68)
  if b then t.2 else t.1

def seed := input 6 [] []

theorem coverage (s : Fin 17) (b : Bool) :
    clock s b < 1288 ∧ ∃ c, run board (view seed) (clock s b) = some c ∧
       c.1=s ∧ c.2 0=b := by
  have h : ∀ j : Fin 17, ∀ d : Bool, clock j d<1288 ∧
      (iterate board seed (clock j d)).map (fun z => (z.s,z.here))=some (j,d) := by
    decide +kernel
  obtain ⟨x,hx,he⟩ := Option.map_eq_some_iff.mp (h s b).2
  exact ⟨(h s b).1,view x,iterate_sound hx,congrArg Prod.fst he,congrArg Prod.snd he⟩

theorem occupied (M : Machine 17)
    (exactPath : ∀ t, t≤1288 → run M (view seed) t = run board (view seed) t)
    (s : Fin 17) (b : Bool) : act M s b ≠ none := by
  obtain ⟨lt,c,g,hs,hb⟩ := coverage s b
  have e := exactPath (clock s b+1) lt
  rw [run_add,run_add board,exactPath _ (by omega),g] at e
  change step M c=step board c at e
  intro bad
  apply total c
  rw [←e]
  rw [←hs,←hb] at bad
  exact Option.map_eq_none_iff.mpr bad

end TM17.Cascade
#print axioms TM17.Cascade.coverage
#print axioms TM17.Cascade.occupied
