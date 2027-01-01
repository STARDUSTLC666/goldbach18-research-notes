import HalfDecode
/-! Simulation by the two-way zero-extended tape. No bound on the
head coordinate, no outside readout in the instruction semantics. -/
set_option autoImplicit false
namespace TM103.Half
open ZeroStart TM16.Nine TM16.Port
variable {σ : Type}

abbrev Config (σ : Type) := σ × (Int → Bool)
def step (p : Rules σ) (x : Config σ) : Option (Config σ) :=
  (p x.1 (x.2 0)).map fun (w,d,s) =>
    let k : Int := if d then 1 else -1
    (s,fun i => if i+k=0 then w else x.2 (i+k))

def view (z : Zipper σ) : Config σ := (z.state,cells z.back z.fore)

theorem one (p : Rules σ) (z : Zipper σ) :
    step p (view z) = (tick p z).map view := by
  rcases z with ⟨q,l,r⟩
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [step,view,c,tick]
  cases p q (front r) with
  | none => rfl
  | some a =>
    obtain ⟨w,d,k⟩ := a
    cases d
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
    · apply congrArg some
      exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

theorem carry (p : Rules σ) (z : Zipper σ) (t : ℕ) :
    iter (step p) (view z) t = (iter (tick p) z t).map view := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (iter _ _ t).bind _ = ((iter _ _ t).bind _).map _
    rw [ih]
    cases iter (tick p) z t with
    | none => rfl
    | some q => exact one p q

theorem erase (q : σ) (l r : Bits) (n : ℕ) :
    view (σ:=σ) ⟨q,l ++ pad false n [],r⟩ = view ⟨q,l,r⟩ := by
  refine Prod.ext rfl ?_
  funext i
  cases i with
  | ofNat i => rfl
  | negSucc i =>
    simp only [view,pad,List.append_nil]
    exact SameBits.extend _ _ i

def init (n : ℕ) := view (input n [] [])
def result (n : ℕ) := view (out [] (emit n []))

theorem data (n : ℕ) :
    iter (step binary) (init n) (duration n) = some (result n) := by
  obtain ⟨a,g⟩ := complete n (2*n+3) le_rfl []
  have h := carry binary (input n (pad false (2*n+3) []) []) (duration n)
  unfold Go at g
  rw [g,Option.map_some] at h
  have e : view (input n (pad false (2*n+3) []) []) = init n := by
    unfold init input pad
    rw [List.append_nil (List.replicate (n+1) true)]
    exact erase _ _ _ _
  rw [e] at h
  exact h.trans (congrArg some (erase 2 [false,false,true] _ _))

theorem converts (n : ℕ) :
    Stops (step binary) (init n) (duration n) ∧
    (∀ m, Parses 0 (fun i => (result n).2 (.ofNat (i+1))) m ↔ m=n) := by
  refine ⟨⟨_,data n,rfl⟩,fun m => ?_⟩
  change Parses 0 (tape (emit n [])) m ↔ m=n
  exact ⟨fun h => unique h (decode n),fun e => e.symm ▸ decode n⟩

def empty (q : U) : Config U := (q,fun _ => false)
theorem blank (t : ℕ) : ¬ Stops (step binary) (empty 0) t := by
  have drift : ∀ k, iter (step binary) (empty 0) k = some (empty 0) ∨
      iter (step binary) (empty 0) k = some (empty 9) := by
    intro k
    induction k with
    | zero => exact Or.inl rfl
    | succ k ih =>
      rw [nextTime]
      rcases ih with h|h
      · right;rw [h];simp [empty,step,binary]
      · left;rw [h];simp [empty,step,binary]
  rintro ⟨x,g,e⟩
  rcases drift t with a|a <;> rw [a] at g <;>
    cases g <;> exact absurd e (by decide +kernel)

end TM103.Half
#print axioms TM103.Half.data
#print axioms TM103.Half.converts
#print axioms TM103.Half.blank
