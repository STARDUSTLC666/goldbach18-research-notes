import Blank105
/-! A global invariant for every blank start of every compatible table.
Whenever there is a mark at or to the right of the head, it is the sole
mark on the whole tape. This blocks both the two-mark launch and even a
single split with a nonempty operand on each side. -/
set_option autoImplicit false
set_option maxHeartbeats 180000000
set_option maxRecDepth 70000
namespace Infer105
open ZeroStart

def Unseeded (x : Tape) : Prop :=
  ∀ j : ℕ, x (.ofNat j)=true → ∀ i, x i=true → i=Int.ofNat j

def white (l : Bits) := l.all (fun b => !b)
def alone : Bits → Bool
  | [] => true
  | b::l => if b then white l else alone l

theorem whiteAt {l : Bits} (h : white l=true) (i : ℕ) : l.getD i false=false := by
  induction l generalizing i with
  | nil => simp
  | cons b l ih =>
    simp [white] at h
    cases i with
    | zero => exact h.1
    | succ i => exact ih (by simpa [white] using h.2) i

theorem aloneAt {l : Bits} (h : alone l=true) {i j : ℕ}
    (p : l.getD i false=true) (q : l.getD j false=true) : i=j := by
  induction l generalizing i j with
  | nil => simp at p
  | cons b l ih =>
    cases b with
    | true =>
      change white l=true at h
      cases i with
      | succ i =>
        have a : l.getD i false=true := p
        rw [whiteAt h] at a
        contradiction
      | zero =>
        cases j with
        | zero => rfl
        | succ j =>
          have a : l.getD j false=true := q
          rw [whiteAt h] at a
          contradiction
    | false =>
      change alone l=true at h
      cases i with
      | zero => contradiction
      | succ i =>
        cases j with
        | zero => contradiction
        | succ j => exact congrArg Nat.succ (ih h p q)

def thin (z : Zip) := white z.fore || (white z.back && alone z.fore)
theorem thinSound {z : Zip} (h : thin z=true) (e : Q) : Unseeded (image e z).2 := by
  intro j hj i hi
  change z.fore.getD j false=true at hj
  simp only [thin,Bool.or_eq_true,Bool.and_eq_true] at h
  rcases h with a|⟨a,b⟩
  · rw [whiteAt a] at hj;contradiction
  cases i with
  | ofNat k =>
    have p : z.fore.getD k false=true := hi
    exact congrArg Int.ofNat (aloneAt b p hj)
  | negSucc k =>
    change z.back.getD k false=true at hi
    rw [whiteAt a] at hi;contradiction

def short (v : ℕ) (s : Fin 16) (k : ℕ) :=
  match iter (tick (table v)) (seed s) k with
  | none => true
  | some z => thin z

def tailCheck (v : ℕ) (s : Fin 16) :=
  match iter (tick (table v)) (seed s) 7 with
  | none => true
  | some z => drift v z ||
    match iter (tick (table v)) z 14 with
    | none => false
    | some u => u.state==z.state && white z.back && white z.fore && white u.back && white u.fore

def bootOK (v : ℕ) (s : Fin 16) := tailCheck v s && (List.range 21).all (short v s)

theorem seedCheck : (digits.all fun v => decide (∀ s, bootOK v s=true))=true := by
  decide +kernel

theorem emptyImage {z : Zip} (e : Q) (l : white z.back=true) (r : white z.fore=true) :
    image e z=(e z.state.val,zero) := by
  refine Prod.ext rfl (funext fun i => ?_)
  cases i with
  | ofNat j => exact whiteAt r j
  | negSucc j => exact whiteAt l j

variable {m : Table} {v : ℕ} {e : Q} {z : Zip}

theorem coast (r : Link m v e) (h : drift v z=true) (k : ℕ)
    {y : Frame} (p : iter (step m) (image e z) k=some y) : Unseeded y.2 := by
  obtain ⟨s,l,f⟩ := z
  simp only [drift,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at h
  obtain ⟨rfl,b⟩ := h
  have : ∃ w, table v s false=some (w,true,s) := by
    rcases b with b|b <;> exact ⟨_,b⟩
  obtain ⟨w,g⟩ := this
  have go : iter (tick (table v)) ⟨s,l,[]⟩ k=some ⟨s,pad w k l,[]⟩ := by
    clear p
    induction k with
    | zero => rfl
    | succ k ih =>
      change (iter _ _ k).bind _ = _
      rw [ih,pad_s]
      change tick _ _ = _
      simp only [tick,show front []=false by rfl,g,Option.map_some]
      rfl
  rw [runMap r,go,Option.map_some,Option.some.injEq] at p
  subst y
  exact thinSound (z:=⟨s,pad w k l,[]⟩) rfl e

theorem boot (r : Link m v e) (hv : v ∈ digits) (s : Fin 16)
    (y : Frame) (k : ℕ) (path : iter (step m) (image e (seed s)) k=some y) : Unseeded y.2 := by
  have a := of_decide_eq_true (List.all_eq_true.mp seedCheck _ hv) s
  rw [bootOK,Bool.and_eq_true] at a
  induction k using Nat.strongRecOn with
  | ind k ih =>
    by_cases l : k<21
    · have c := List.all_eq_true.mp a.2 k (List.mem_range.mpr l)
      rw [runMap r] at path
      unfold short at c
      cases g : iter (tick (table v)) (seed s) k with
      | none => simp [g] at path
      | some u =>
        rw [g,Option.map_some,Option.some.injEq] at path
        rw [g] at c
        subst y
        exact thinSound c _
    have d := a.1
    unfold tailCheck at d
    have split : 7+(k-7)=k := by omega
    rw [←split,iter_add,runMap r] at path
    cases g : iter (tick (table v)) (seed s) 7 with
    | none => simp [g] at path
    | some u =>
      rw [g,Option.map_some,Option.bind_some] at path
      rw [g,Bool.or_eq_true] at d
      rcases d with h|h
      · exact coast r h _ path
      cases t : iter (tick (table v)) u 14 with
      | none => simp [t] at h
      | some w =>
        simp only [t,Bool.and_eq_true,beq_iff_eq] at h
        obtain ⟨⟨⟨⟨same,b⟩,c⟩,f⟩,j⟩ := h
        have eq : image e w=image e u := by rw [emptyImage _ f j,emptyImage _ b c,same]
        rw [show k-7=14+(k-21) by omega,iter_add,runMap r,t,Option.map_some,eq,Option.bind_some] at path
        apply ih (7+(k-21)) (by omega)
        rw [iter_add,runMap r,g,Option.map_some,Option.bind_some]
        exact path

theorem neverSeeds (h : Classified m) {s : Fin 16} {k : ℕ} {y : Frame}
    (path : iter (step m) (s,zero) k=some y) : Unseeded y.2 := by
  obtain ⟨d,u,hv,num,r⟩ := classLink h
  obtain ⟨i,l,rfl⟩ := num.2 s
  apply boot r hv ⟨i,l⟩ y k
  rw [blankView]
  exact path

end Infer105
#print axioms Infer105.neverSeeds
