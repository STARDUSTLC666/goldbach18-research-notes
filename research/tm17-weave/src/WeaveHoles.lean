import WeavePair
/-! A table with either of its two exposed instructions blank cannot
bootstrap. The finite certificates end in an actual stop, a one- or
two-state sweep, or an exact two-step cycle. -/
set_option autoImplicit false
set_option maxHeartbeats 68000000
set_option maxRecDepth 24000
namespace TM17.Weave.Holes

def visible (x : Tape 17) : Prop :=
  (x.s=15 → x.here=false ∧
    ¬(x.right[0]?.getD false=true ∧ x.right[1]?.getD false=true)) ∧
  (x.s=1 → x.right[1]?.getD false=false)
instance (x : Tape 17) : Decidable (visible x) := by unfold visible;infer_instance

def flow (w : Wiring) (x : Tape 17) : Prop :=
  x.s≠15 ∧ x.s≠1 ∧ x.here=false ∧
    match act (table w) x.s false with
    | none => False
    | some (_,d,j) => j≠15 ∧ j≠1 ∧ (if d then x.right else x.left)=[] ∧
      match act (table w) j false with
      | none => False
      | some (_,e,k) => d=e ∧ k=x.s
instance (w : Wiring) (x : Tape 17) : Decidable (flow w x) := by
  unfold flow
  split
  · infer_instance
  · split <;> split <;> infer_instance

def bounce (w : Wiring) (x : Tape 17) : Prop :=
  visible x ∧ match finiteStep (table w) x with
    | none => False
    | some y => visible y ∧ finiteStep (table w) y=some x
instance (w : Wiring) (x : Tape 17) : Decidable (bounce w x) := by
  unfold bounce;split <;> infer_instance

def cert (w : Wiring) : ℕ → Tape 17 → Prop
  | 0, x => flow w x ∨ bounce w x
  | n+1, x => visible x ∧ match finiteStep (table w) x with
    | none => True
    | some y => cert w n y
instance (w : Wiring) (n : ℕ) (x : Tape 17) : Decidable (cert w n x) := by
  induction n generalizing x with
  | zero => rw [cert];infer_instance
  | succ n ih =>
    rw [cert]
    split
    · infer_instance
    · rename_i y _
      letI := ih y
      infer_instance

variable {w : Wiring} {x y : Tape 17}

theorem flows (h : flow w x) :
    ∃ y, finiteStep (table w) x=some y ∧ flow w y := by
  obtain ⟨s,l,c,r⟩ := x
  obtain ⟨p,b,rfl,h⟩ := h
  change (match act (table w) s false with
    | none => False
    | some (_,d,j) => j≠15 ∧ j≠1 ∧ (if d then r else l)=[] ∧
      match act (table w) j false with
      | none => False
      | some (_,e,k) => d=e ∧ k=s) at h
  cases z : act (table w) s false with
  | none => rw [z] at h;contradiction
  | some a =>
    obtain ⟨v,d,j⟩ := a
    rw [z] at h
    obtain ⟨p',b',endpt,k⟩ := h
    cases f : act (table w) j false with
    | none => rw [f] at k;contradiction
    | some a =>
      obtain ⟨u,e,k1⟩ := a
      rw [f] at k
      obtain ⟨rfl,eq⟩ := k
      subst k1
      cases d
      · change l=[] at endpt
        subst l
        refine ⟨⟨j,[],false,v::r⟩,?_,p',b',rfl,?_⟩
        · change (act (table w) s false).map _=_
          rw [z];rfl
        · simp only [f,z]
          simp [p,b]
      · change r=[] at endpt
        subst r
        refine ⟨⟨j,v::l,false,[]⟩,?_,p',b',rfl,?_⟩
        · change (act (table w) s false).map _=_
          rw [z];rfl
        · simp only [f,z]
          simp [p,b]

theorem bounces (h : bounce w x) :
    ∃ y, finiteStep (table w) x=some y ∧ bounce w y := by
  obtain ⟨a,h⟩ := h
  cases e : finiteStep (table w) x with
  | none => rw [e] at h;contradiction
  | some y =>
    rw [e] at h
    obtain ⟨b,k⟩ := h
    refine ⟨y,rfl,b,?_⟩
    rw [k]
    exact ⟨a,e⟩

theorem here {n : ℕ} (h : cert w n x) : visible x := by
  cases n with
  | succ n => exact h.1
  | zero =>
    rcases h with h|h
    · exact ⟨fun e => (h.1 e).elim,fun e => (h.2.1 e).elim⟩
    · exact h.1

theorem stays (h : cert w 0 x) : ∃ y, finiteStep (table w) x=some y ∧ cert w 0 y := by
  rcases h with h|h
  · obtain ⟨y,g,r⟩ := flows h
    exact ⟨y,g,Or.inl r⟩
  · obtain ⟨y,g,r⟩ := bounces h
    exact ⟨y,g,Or.inr r⟩

theorem later {n : ℕ} (h : cert w n x) (g : finiteStep (table w) x=some y) :
    cert w (n-1) y := by
  cases n with
  | zero =>
    obtain ⟨z,k,r⟩ := stays h
    rw [g] at k
    cases k
    exact r
  | succ n =>
    rw [cert,g] at h
    exact h.2

theorem sound {n : ℕ} (h : cert w n x) {t : ℕ} (g : Go (table w) t x y) :
    cert w (n-t) y := by
  induction t generalizing y with
  | zero =>
    change some x=some y at g
    cases g
    exact h
  | succ t ih =>
    change (iterate (table w) x t).bind (finiteStep (table w)) = some y at g
    cases e : iterate (table w) x t with
    | none => rw [e] at g;contradiction
    | some u =>
      rw [e] at g
      exact later (ih e) g

def switch (z : Option (Move 17)) (side : Bool) : Wiring :=
  if side then ⟨z,none⟩ else ⟨none,z⟩

theorem tree : ∀ (side b d : Bool) (j s : Fin 17),
    cert (switch (some (b,d,j)) side) 11 (vacant s) := by
  intro side b d
  cases side <;> cases b <;> cases d <;> decide +kernel

theorem checked (side : Bool) (z : Option (Move 17)) (s : Fin 17) :
    cert (switch z side) 11 (vacant s) := by
  cases z with
  | none => exact (show ∀ (u : Bool) (v : Fin 17),
      cert (switch none u) 11 (vacant v) by decide +kernel) side s
  | some a =>
    obtain ⟨b,d,j⟩ := a
    exact tree side b d j s

end TM17.Weave.Holes
