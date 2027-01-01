import EJEntry
/-! Normal forms, exact halting times and drift. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

inductive Tail : Frame → Prop where
  | scan (s : S) (l : Bits) (ok : s=F ∨ s=N ∨ s=E) : Tail (view ⟨s,l,[]⟩)
  | bead (l : Bits) : Tail (view ⟨E,false::l,[true]⟩)

def Live (x : Frame) := Land x ∨ ∃ y, ZeroStart.Path step x y ∧ Tail y

def Result (x : Frame) : Option ℕ → Prop
  | none => Live x
  | some t => Stops step x t

def delay (n : ℕ) (z : Option ℕ) := z.map (fun t => n+t)

theorem livePull {x y : Frame} (p : ZeroStart.Path step x y) (h : Live y) : Live x := by
  rcases h with ⟨c,l,e,q⟩|⟨a,b,d⟩
  · exact Or.inl ⟨c,l,e,p.trans q⟩
  · exact Or.inr ⟨a,p.trans b,d⟩

theorem earlier {x y : Zipper S} (p : Runs x y) (h : Live (view y)) : Live (view x) :=
  livePull (liftPath p) h

theorem atTail {x : Frame} (h : Tail x) : Live x := Or.inr ⟨x,ZeroStart.Path.refl _ _,h⟩

theorem shifted {x y : Frame} {n : ℕ} {z : Option ℕ} (e : iter step x n = some y)
    (h : Result y z) : Result x (delay n z) := by
  cases z with
  | none => exact livePull ⟨_,e⟩ h
  | some t => exact stop_join e h

theorem observed {x y : Zipper S} {n : ℕ} (e : iter (tick prog) x n=some y) :
    iter step (view x) n=some (view y) := by
  rw [iterObserve]
  exact congrArg (Option.map view) e

theorem via {x y : Zipper S} (n : ℕ) {z : Option ℕ}
    (e : iter (tick prog) x n=some y) (h : Result (view y) z) :
    Result (view x) (delay n z) := shifted (observed e) h

theorem slideBead (l : Bits) :
    iter step (view ⟨E,false::l,[true]⟩) 5 =
      some (view ⟨E,false::false::l,[true]⟩) := by
  have h : iter (tick prog) ⟨E,false::l,[true]⟩ 5 =
      some ⟨E,false::false::l,[true]⟩ := by rfl
  exact observed h

theorem tailGrows {x : Frame} (b : Tail x) (n : ℕ) :
    ∃ t y, n ≤ t ∧ iter step x t=some y := by
  induction n generalizing x with
  | zero => exact ⟨0,x,le_rfl,rfl⟩
  | succ n ih =>
    have next : ∃ t y, 0 < t ∧ iter step x t=some y ∧ Tail y := by
      cases b with
      | scan s l ok =>
        rcases ok with rfl|rfl|rfl
        · exact ⟨1,_,by omega,observed (x:=⟨F,l,[]⟩) rfl,.scan F (true::l) (by simp)⟩
        · exact ⟨1,_,by omega,observed (x:=⟨N,l,[]⟩) rfl,.scan N (true::l) (by simp)⟩
        · exact ⟨1,_,by omega,observed (x:=⟨E,l,[]⟩) rfl,.scan E (false::l) (by simp)⟩
      | bead l => exact ⟨5,_,by omega,slideBead l,.bead _⟩
    obtain ⟨t,y,lo,e,h⟩ := next
    obtain ⟨u,z,hi,f⟩ := ih h
    exact ⟨t+u,z,by omega,followed e f⟩

theorem liveNever {x : Frame} (h : Live x) (t : ℕ) : ¬Stops step x t := by
  intro stop
  rcases h with ⟨c,l,hc,u,p⟩|⟨y,⟨u,p⟩,tail⟩
  · have bad := (stop_split p stop).2
    rcases hc with rfl|rfl
    · have b := rowBound 5 l
      obtain ⟨i,q⟩ := b
      exact (escape (c:=5) (w:=6) (by omega) (by omega) oddLap q
        (ZeroStart.Path.refl _ _)).1 _ bad
    · exact (allRows (n:=10) ⟨by omega,by omega⟩ l).1 _ bad
  · obtain ⟨v,z,lo,a⟩ := tailGrows tail (t+1)
    have := (stop_split (followed p a) stop).1
    omega

theorem exactResult {x : Frame} {z : Option ℕ} (h : Result x z) (t : ℕ) :
    Stops step x t ↔ z=some t := by
  cases z with
  | none => exact ⟨fun st => (liveNever h t st).elim,by intro e;contradiction⟩
  | some u =>
    change Stops step x u at h
    constructor
    · intro e
      obtain ⟨_,a,_⟩ := show Stops step x u from h
      obtain ⟨_,b,_⟩ := show Stops step x t from e
      have y := (stop_split a e).1
      have j := (stop_split b h).1
      rw [show u=t by omega]
    · intro e
      exact Option.some.inj e ▸ h

end TM103.Stack
#print axioms TM103.Stack.exactResult
