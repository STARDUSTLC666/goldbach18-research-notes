import Run105
import SwitchClock
/-! All nine tables follow the original single-row trial until an exit.
The state after M0 can masquerade as B for just one step. A zero there
would put the logical machine in a permanent cycle, impossible before
a finite exit. -/
set_option autoImplicit false
set_option maxHeartbeats 26000000
set_option maxRecDepth 12000
namespace Infer105.Rows
open ZeroStart TM104.Switch TM104.Switch.S

def tag (v : ℕ) : S → Fin 16
  | N => 0 | A => 1 | B => 2 | D => 3 | E => 4 | F => 5 | G => 6 | H => 7
  | I => 8 | J => 9 | K => 10 | L => 11 | M => 12 | O => 13 | P => 14
  | .Q => 15 | X => ix v

def castZip (v : ℕ) (z : Zipper S) : Zip := ⟨tag v z.state,z.back,z.fore⟩
def aliasZip (v : ℕ) (z : Zipper S) : Zip := ⟨ix (v/16),z.back,z.fore⟩
def Rel (v : ℕ) (z : Zipper S) (u : Zip) : Prop :=
  u=castZip v z ∨ (z.state=B ∧ front z.back=false ∧ u=aliasZip v z)

def guardEdge (v : ℕ) (s : S) (b : Bool) : Bool :=
  match prog s b with
  | none => true
  | some (w,d,t) =>
    table v (tag v s) b == some (w,d,if s=M ∧ b=false then ix (v/16) else tag v t)

variable {v : ℕ} {t : ℕ} {z w : Zipper S} {u : Zip}

theorem edges (hv : v ∈ digits) (s : S) (b : Bool) : guardEdge v s b=true := by
  simp [digits] at hv
  cases s <;> cases b <;> rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem aliasOne (hv : v ∈ digits) : table v (ix (v/16)) true=some (true,true,2) := by
  simp [digits] at hv
  rcases hv with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> decide +kernel

theorem forward (hv : v ∈ digits) (h : Rel v z u)
    (quiet : ¬ signal (view .small z)) (a : tick prog z=some w) :
    ∃ y, tick (table v) u=some y ∧ Rel v w y := by
  obtain ⟨s,l,r⟩ := z
  rcases h with rfl|⟨b,c,rfl⟩
  · simp only [tick] at a
    cases g : prog s (front r) with
    | none => simp [g] at a
    | some val =>
      obtain ⟨p,d,k⟩ := val
      rw [g,Option.map_some,Option.some.injEq] at a
      subst w
      have f := edges hv s (front r)
      rw [guardEdge,g,beq_iff_eq] at f
      simp only [tick,castZip,f,Option.map_some]
      refine ⟨_,rfl,?_⟩
      split
      next ok =>
        obtain ⟨rfl,e⟩ := ok
        rw [e,prog] at g
        obtain ⟨rfl,rfl,rfl⟩ : false=p ∧ true=d ∧ B=k := by simpa using g
        exact Or.inr ⟨rfl,rfl,rfl⟩
      next => left;cases d <;> rfl
  · change s=B at b
    subst s
    change front l=false at c
    have e : front r=true := by
      by_contra! g
      apply quiet
      refine ⟨.inr rfl,?_,?_⟩
      · change r.getD 0 false=false
        rw [←List.headD_eq_getD]
        exact Bool.eq_false_iff.mpr g
      · change l.getD 0 false=false
        rw [←List.headD_eq_getD];exact c
    simp only [tick,e,prog,Option.map_some,Option.some.injEq] at a
    subst w
    simp only [tick,aliasZip,e,aliasOne hv,Option.map_some]
    exact ⟨_,rfl,Or.inl rfl⟩

theorem transfer (hv : v ∈ digits) (a : iter (tick prog) z t=some w)
    (st : tick prog w=none) :
    ∃ y, iter (tick (table v)) (castZip v z) t=some y ∧ Rel v w y := by
  have run : ∀ k, k ≤ t → ∀ x, iter (tick prog) z k=some x →
      ∃ y, iter (tick (table v)) (castZip v z) k=some y ∧ Rel v x y := by
    intro k
    induction k with
    | zero =>
      intro _ x eq
      have e : z=x := Option.some.inj eq
      subst x
      exact ⟨_,rfl,Or.inl rfl⟩
    | succ k ih =>
      intro hk x eq
      change (iter _ _ k).bind _ = _ at eq
      cases g : iter (tick prog) z k with
      | none => simp [g] at eq
      | some b =>
        rw [g] at eq
        obtain ⟨y,r,h⟩ := ih (by omega) _ g
        have hit : Stops (tick prog) z t := ⟨w,a,st⟩
        have silent := sourceQuiet (stop_split g hit).2 (by omega) .small
        rw [iter_add,r]
        exact forward hv h silent eq
  exact run t (by omega) _ a

theorem terminal (hv : v ∈ digits) (a : iter (tick prog) z t=some w)
    {b : Bool} (st : Exit b w) :
    iter (tick (table v)) (castZip v z) t=some (castZip v w) := by
  obtain ⟨y,r,h⟩ := transfer hv a (exitStop st)
  rcases h with rfl|⟨e,_⟩
  · exact r
  · have l := st.tag
    rw [e] at l
    cases b <;> contradiction

theorem uniform (n : ℕ) (hn : 4≤n) :
    ∃ (b : Bool) (z : Zipper S) (t : ℕ), Answer n b z ∧
      n≤t+3 ∧ (b=true ↔ HasPair n) ∧ ∀ v ∈ digits,
        iter (tick (table v)) (castZip v (TM104.Switch.start n 2)) t=some (castZip v z) := by
  obtain ⟨b,z,t,h,r⟩ := TM104.Switch.run n hn
  have g := (shape h).1
  exact ⟨b,z,t,h,delay _ _ _ hn r (exitStop g),answerIff h,fun _ hv => terminal hv r g⟩
end Infer105.Rows
#print axioms Infer105.Rows.uniform
