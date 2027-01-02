import Trace105
import NoSeed
/-! Lift small tables to sixteen states; compare with the accepted
seventeen-state blank search on the very same single-row trace. -/
set_option autoImplicit false
set_option maxHeartbeats 45000000
set_option maxRecDepth 80000
namespace Infer105.General
open ZeroStart
variable {r : ℕ}
def answer (z : Sample) (i : ℕ) (s : Fin r) : Option (Instr (Fin r)) :=
  if digit z i=8 then none else some (writeBit z i,direction z i,s)
def Consistent (z : Sample) (m : Machine r) (q : ℕ → Fin r) :=
  ∀ i, obs z i=true → m (q i) (readBit z i)=answer z i (q (i+1))
def Matches (m : Machine r) := ∃ q, Consistent sample m q
abbrev Config (r : ℕ) := Fin r × Tape
def advance (m : Machine r) (c : Config r) : Option (Config r) :=
  (m c.1 (c.2 0)).map fun (w,d,q) =>
    let move : ℤ := if d then 1 else -1
    (q,fun i => let j := i+move; if j=0 then w else c.2 j)
def Builds (m : Machine r) :=
  ∃ s k y, iter (advance m) (s,zero) k=some y ∧ ¬Unseeded y.2
def Follows (m : Machine r) (z : Zipper (Fin r)) (i : ℕ) : ℕ → Bool
  | 0 => (front z.fore == readBit whole i) && (digit whole i == 8) &&
           (m z.state (front z.fore)).isNone
  | k+1 =>
    match m z.state (front z.fore) with
    | none => false
    | some (w,d,q) => (front z.fore == readBit whole i) && (digit whole i != 8) &&
        (w == writeBit whole i) && (d == direction whole i) &&
        Follows m (swing z.back z.fore (w,d,q)) (i+1) k

theorem extracts (m : Machine r) (z : Zipper (Fin r)) (i k : ℕ) (ok : Follows m z i k=true) :
    ∃ u : ℕ → Fin r, u i=z.state ∧ ∀ j, i ≤ j → j ≤ i + k →
      m (u j) (readBit whole j)=answer whole j (u (j+1)) := by
  induction k generalizing z i with
  | zero =>
    simp only [Follows,Bool.and_eq_true,beq_iff_eq,Option.isNone_iff_eq_none] at ok
    refine ⟨fun _ => z.state,rfl,?_⟩
    intro j a b
    have e : j=i := by omega
    subst j
    simp only [answer,ok.1.2,ite_true,←ok.1.1,ok.2]
  | succ k ih =>
    rw [Follows] at ok
    cases d : m z.state (front z.fore) with
    | none => simp [d] at ok
    | some a =>
      obtain ⟨w,r,s⟩ := a
      simp only [d,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
      obtain ⟨⟨⟨⟨b,h⟩,a⟩,c⟩,run⟩ := ok
      obtain ⟨u,g,f⟩ := ih _ _ run
      refine ⟨fun j => if j=i then z.state else u j,by simp,?_⟩
      intro j l t
      by_cases x : j=i
      · subst j
        have first : u (i+1)=s := by rw [g];cases r <;> rfl
        simp [answer,←b,d,h,first,←a,←c]
      · simp only [ite_eq_right x,ite_eq_right (by omega : j+1≠i)]
        exact f _ (by omega) (by omega)

theorem sparsen {m : Machine r} {u : ℕ → Fin r} (h : Consistent whole m u) :
    Consistent sample m u := by
  intro j a
  have ⟨l,r,b⟩ := of_decide_eq_true a
  change j<16+1434 at r
  have t := List.all_eq_true.mp subsetChecked (j-16) (List.mem_range.mpr (by omega))
  rw [testSubset,show 16+(j-16)=j by omega,beq_iff_eq] at t
  have eq : digit sample j=digit whole j := by
    split at t
    · exact t
    · omega
  have f := h j (decide_eq_true ⟨l,r,eq ▸ b⟩)
  simpa only [readBit,answer,writeBit,direction,eq] using f

theorem records {m : Machine r} {initial : Zipper (Fin r)} (h : Follows m initial 16 1433=true) :
    Matches m := by
  obtain ⟨u,_,f⟩ := extracts _ _ _ _ h
  refine ⟨u,sparsen ?_⟩
  intro j a
  obtain ⟨l,r,_⟩ := of_decide_eq_true a
  change j<16+1434 at r
  exact f _ l (by omega)


def liftState (h : r≤16) (q : Fin r) : Fin 16 := ⟨q.val,by omega⟩
def liftTable (h : r≤16) (m : Machine r) : Table :=
  fun i b => if l : i.val<r then (m ⟨i.val,l⟩ b).map (fun (w,d,u) => (w,d,liftState h u))
    else none
theorem relabel (h : r≤16) (m : Machine r) (u : Fin r) (b : Bool) :
    liftTable h m (liftState h u) b=(m u b).map (fun (w,d,v) => (w,d,liftState h v)) := by
  simp [liftTable,liftState]

theorem keep (h : r≤16) {m : Machine r} (a : Matches m) :
    ∃ q, Infer105.Consistent sample (liftTable h m) q := by
  obtain ⟨q,g⟩ := a
  refine ⟨fun i => liftState h (q i),?_⟩
  intro j b
  rw [relabel,g j b]
  unfold answer Infer105.answer
  split <;> rfl

def liftFrame (h : r≤16) (y : Config r) : Frame := (liftState h y.1,y.2)

theorem preserve (h : r≤16) (m : Machine r) (x y : Config r) (k : ℕ)
    (a : iter (advance m) x k=some y) :
    iter (step (liftTable h m)) (liftFrame h x) k=some (liftFrame h y) := by
  induction k generalizing y with
  | zero =>
    have : x=y := Option.some.inj a
    rw [this];rfl
  | succ k ih =>
    change (iter _ _ k).bind _ = _ at a ⊢
    cases g : iter (advance m) x k with
    | none => simp [g] at a
    | some u =>
      rw [g,Option.bind_some] at a
      rw [ih _ g,Option.bind_some]
      unfold advance at a
      simp only [step,liftFrame,relabel]
      cases d : m u.1 (u.2 0) with
      | none => simp [d] at a
      | some z =>
        obtain ⟨w,b,s⟩ := z
        rw [d,Option.map_some,Option.some.injEq] at a
        subst y
        rfl

def approved : Machine 17 := fun s b =>
  if b then (Glory.machine s).2 else (Glory.machine s).1
def row11 : Zipper (Fin 17) := ⟨13,[],pad false 7 [true,false,true]⟩

theorem read17 : Follows approved row11 16 1433=true := by decide +kernel
theorem upper : Matches approved ∧ Builds approved ∧ Certified Glory.machine := by
  refine ⟨records read17,⟨0,177,Glory.beginAt 8,Glory.openRow,?_⟩,Glory.certified⟩
  intro a
  have t := a 1 rfl (-1) rfl
  contradiction
end Infer105.General
#print axioms Infer105.General.upper
#print axioms Infer105.General.preserve
