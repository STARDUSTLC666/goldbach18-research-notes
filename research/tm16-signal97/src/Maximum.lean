import Run16
/-! Comparison against the explicit 17-state table of dukedomlyx with
OpenAI Codex, official commit 18907f35d5d7f9b31c3ae4941987166c03a012dc.
All states here use the original numbering C, A, B, D, ..., Q, except
that the quotient removes O and sends its incoming edge to B. -/
set_option autoImplicit false
set_option maxHeartbeats 38000000
set_option maxRecDepth 18000
namespace TM17.Bound16

def ref : Machine 17
  | 0 => (some (true,false,5),some (true,false,6))
  | 1 => (some (false,true,10),some (true,true,1))
  | 2 => (some (false,false,0),some (true,true,2))
  | 3 => (some (false,true,2),some (true,false,15))
  | 4 => (some (false,false,9),some (false,true,15))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (false,false,7),some (false,false,6))
  | 7 => (some (true,false,8),some (true,false,7))
  | 8 => (some (false,true,1),some (false,true,11))
  | 9 => (some (false,true,9),some (false,true,15))
  | 10 => (some (false,true,13),some (false,true,3))
  | 11 => (some (false,true,5),some (true,true,11))
  | 12 => (some (false,true,2),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,2))
  | 14 => (none,some (true,true,2))
  | 15 => (some (true,false,16),some (true,true,15))
  | _ => (some (false,false,4),some (false,false,14))

def quotient16 : Machine 16
  | 0 => (some (true,false,5),some (true,false,6))
  | 1 => (some (false,true,10),some (true,true,1))
  | 2 => (some (false,false,0),some (true,true,2))
  | 3 => (some (false,true,2),some (true,false,14))
  | 4 => (some (false,false,9),some (false,true,14))
  | 5 => (some (true,true,5),some (true,false,12))
  | 6 => (some (false,false,7),some (false,false,6))
  | 7 => (some (true,false,8),some (true,false,7))
  | 8 => (some (false,true,1),some (false,true,11))
  | 9 => (some (false,true,9),some (false,true,14))
  | 10 => (some (false,true,13),some (false,true,3))
  | 11 => (some (false,true,5),some (true,true,11))
  | 12 => (some (false,true,2),some (true,false,6))
  | 13 => (some (true,true,13),some (true,true,2))
  | 14 => (some (true,false,15),some (true,true,14))
  | _ => (some (false,false,4),some (false,false,2))

def sharp : Machine 16
  | 0 => (some (true,false,12),some (true,false,2))
  | 1 => (some (false,false,4),some (false,false,3))
  | 2 => (some (false,false,6),some (false,false,2))
  | 3 => (some (false,false,0),some (true,true,3))
  | 4 => (some (false,false,9),some (false,true,5))
  | 5 => (some (true,false,1),some (true,true,5))
  | 6 => (some (true,false,11),some (true,false,6))
  | 7 => (some (false,true,12),some (true,true,7))
  | 8 => (some (false,true,14),some (true,true,8))
  | 9 => (some (false,true,9),some (false,true,5))
  | 10 => (some (false,true,3),some (true,false,5))
  | 11 => (some (false,true,8),some (false,true,7))
  | 12 => (some (true,true,15),some (true,false,10))
  | 13 => (some (true,true,13),some (true,true,3))
  | 14 => (some (false,true,13),some (false,true,10))
  | _ => (none,some (true,false,0))

def observation (i : ℕ) := (writeBit (16+i),direction (16+i))

def Matches {k : ℕ} (m : Machine k) (s : Fin k) (n : ℕ) :=
  ∀ i, i<n → ink m s i=some (observation i)

def segment {k : ℕ} (m : Machine k) : ℕ → ℕ → Tape k → Bool
  | 0,_,_ => true
  | n+1,t,x =>
    match act m x.s x.here with
    | none => false
    | some u =>
      ((u.1,u.2.1)==observation t) && segment m n (t+1) (moveTape x u)

theorem valid {k : ℕ} {m : Machine k} {x : Tape k} {n t : ℕ}
    (h : segment m n t x=true) (i : ℕ) (hi : i<n) :
    (run m (view x) i).bind (fun c =>
      (act m c.1 (c.2 0)).map fun u => (u.1,u.2.1))=some (observation (t+i)) := by
  induction n generalizing x t i with
  | zero => omega
  | succ n ih =>
    rw [segment] at h
    cases a : act m x.s x.here with
    | none => rw [a] at h;contradiction
    | some u =>
      rw [a] at h
      dsimp only at h
      rw [Bool.and_eq_true,beq_iff_eq] at h
      cases i with
      | zero =>
        change (act m x.s x.here).map _=_
        rw [a,Option.map_some,h.1,Nat.add_zero]
      | succ i =>
        have go : Go m 1 x (moveTape x u) := by
          change (act m x.s x.here).map (moveTape x)=_
          rw [a];rfl
        rw [show i+1=1+i by omega,run_add,iterate_sound go,Option.bind_some,
          show t+(1+i)=t+1+i by omega]
        exact ih h.2 _ (by omega)

theorem fromSegment {k : ℕ} {m : Machine k} {s : Fin k} {n : ℕ}
    (h : segment m n 0 (vacant s)=true) : Matches m s n := by
  intro i l
  have g := valid h i l
  rw [view_vacant,Nat.zero_add] at g
  exact g

theorem refMoves : Matches ref 0 204 := fromSegment (by decide +kernel)
theorem sharpMoves : Begins sharp 0 := fromSegment (n:=204) (m:=sharp) (s:=0) (by decide +kernel)
theorem liveMoves : Begins quotient16 0 := fromSegment (n:=204) (m:=quotient16) (s:=0) (by decide +kernel)
theorem realStop : haltAt sharp (blank 0) 204 :=
  stop204 sharpMoves ⟨15,false,rfl⟩
theorem complete : ¬Missing quotient16 := by
  unfold Missing
  decide +kernel

def Agrees (m : Machine 16) (d : ℕ) :=
  ∀ i, i<d → ink m 0 i=ink ref 0 i

theorem agreesIff {m : Machine 16} : Agrees m 204 ↔ Begins m 0 := by
  constructor
  · intro h i l; exact (h i l).trans (refMoves i l)
  · intro h i l; exact (h i l).trans (refMoves i l).symm

theorem canMove : ink ref 0 204 ≠ none := by
  have a : (iterate ref (vacant 0) 204).isSome = true := by decide +kernel
  have b : ((iterate ref (vacant 0) 204).bind fun x => act ref x.s x.here).isSome = true := by
    decide +kernel
  obtain ⟨x,e⟩ := Option.isSome_iff_exists.mp a
  rw [e,Option.bind_some] at b
  have z := iterate_sound e
  rw [view_vacant] at z
  unfold ink
  rw [z,Option.bind_some]
  change Option.map _ (act ref x.s x.here) ≠ none
  exact fun f => Option.isSome_iff_ne_none.mp b (Option.map_eq_none_iff.mp f)

theorem cap (d : ℕ) :
    (∃ m : Machine 16, Agrees m d ∧ ∃ t, haltAt m (blank 0) t) ↔ d≤204 := by
  constructor
  · rintro ⟨m,h,t,g⟩
    by_contra! b
    have f := stop204 ((agreesIff (m:=m)).mp (fun i l => h i (by omega))) (hasHole g)
    exact canMove ((h 204 b).symm.trans (haltInk f))
  · intro h
    exact ⟨sharp,fun i l => agreesIff.mpr sharpMoves i (by omega),204,realStop⟩

variable {m : Machine 16} {c : Config 16}
theorem afterStop {i j : ℕ} (h : haltAt m c i) (lt : i<j) : run m c j=none := by
  obtain ⟨x,r,z⟩ := h
  have f : run m c (i+1)=none := by
    change (run m c i).bind (step m)=_
    rw [r,Option.bind_some,z]
  rw [show j=i+1+(j-(i+1)) by omega,run_add,f]
  rfl

theorem deterministic {i j : ℕ} (h : haltAt m c i) (g : haltAt m c j) : i=j := by
  rcases lt_trichotomy i j with a|a|a
  · obtain ⟨x,e,_⟩ := g
    rw [afterStop h a] at e;contradiction
  · exact a
  · obtain ⟨x,e,_⟩ := h
    rw [afterStop g a] at e;contradiction

theorem forcedTime {t : ℕ} (a : Agrees m 204) (stop : haltAt m (blank 0) t) : t=204 :=
  deterministic stop (stop204 (agreesIff.mp a) (hasHole stop))

end TM17.Bound16
#print axioms TM17.Bound16.cap
#print axioms TM17.Bound16.forcedTime
