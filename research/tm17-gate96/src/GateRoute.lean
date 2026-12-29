import GateFold
/-! A genuine detour at E0 still lies inside the obstruction. -/
set_option autoImplicit false
set_option maxHeartbeats 1500000
namespace TM17.Gate

theorem threeRight {m : M} {u : Word} {s z t : State}
    (a : act m s (u 0) = some (false,true,z)) (b : u 1 = true) (c : u 2 = true)
    (e : act m z true = some (true,true,t)) (f : act m t true = some (true,true,2)) :
    run m (s,u) 3 =
      some (2,move (move (move u false true) true true) true true) := by
  let v := move u false true
  let v' := move v true true
  have a1 : act m z (v 0) = some (true,true,t) := by
    change act m z (u 1) = _
    rw [b];exact e
  have a2 : act m t (v' 0) = some (true,true,2) := by
    change act m t (u 2) = _
    rw [c];exact f
  rw [headStep,one a,Option.bind_some,headStep,one a1,Option.bind_some]
  exact one a2

def detour (s : State) : Row 17 :=
  if s = 4 then (some (true,true,15),(fold 4).2) else fold s

theorem different : act fold 4 false = some (true,false,15) ∧
    act detour 4 false = some (true,true,15) := by
  exact ⟨rfl,rfl⟩

theorem exchange (u : Word) (zero : u 0 = false) (right : u 1 = true) :
    run detour (4,u) 3 = run fold (4,u) 1 := by
  have a : act detour 4 (u 0) = some (true,true,15) := by rw [zero];rfl
  have b : act detour 15 (move u true true 0) = some (true,false,15) := by
    change act detour 15 (u 1) = _
    rw [right];rfl
  have c : act detour 15 (move (move u true true) true false 0) =
      some (true,false,15) := rfl
  have d : act fold 4 (u 0) = some (true,false,15) := by rw [zero];rfl
  rw [headStep,one a,Option.bind_some,headStep,one b,Option.bind_some]
  change step detour (15,move (move u true true) true false) = step fold (4,u)
  rw [one c,one d]
  congr 2
  funext i
  simp [move]
  by_cases h : i + -1 + -1 = 0
  · have f : i + -1 = 1 := by omega
    simp [f,right]
  · simp [h]

theorem detours : changesSix detour ∧ finiteTest detour ∧ sweep detour := by
  refine ⟨?_,?_,?_⟩
  · intro s b out
    have ne : s ≠ 4 := fun e => out (.inl (.inl e))
    simp [act,detour,ne]
  · intro s a
    rcases a with rfl|rfl
    · let u := move (move (blocks 5 5) false false) true true
      exact ⟨5,5,4,(15,move (move (move u true true) true false) true false),
        by decide,by decide,rfl,rfl⟩
    · exact ⟨5,5,0,(15,move (blocks 5 5) false false),by decide,by decide,rfl,rfl⟩
  · let u := blocks 0 5
    exact ⟨u,2,(9,move (move u false false) false true),9,4,rfl,rfl,rfl,rfl,rfl,rfl⟩

#print axioms threeRight
#print axioms exchange
#print axioms detours
end TM17.Gate
