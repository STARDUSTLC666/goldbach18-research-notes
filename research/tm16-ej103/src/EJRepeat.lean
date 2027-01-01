import EJLocal
/-! The only possible repeating tails are a blank scan and a single
traveling mark. In head-relative coordinates their least periods are 1 and 5. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
namespace TM103.Stack
open ZeroStart TM102.EJ TM102.EJ.S

def emptyE := view ⟨E,[],[]⟩
def singleE := view ⟨E,[],[true]⟩

theorem emptyFixed : step emptyE=some emptyE := by
  unfold emptyE
  rw [stepView]
  exact congrArg some (rightEq E (show SameBits [false] [] from SameBits.zeros 1) (SameBits.refl []))

theorem singleFive : iter step singleE 5=some singleE := by
  unfold singleE
  rw [rightEq E (show SameBits [] [false] from (SameBits.zeros 1).symm) (SameBits.refl _)]
  rw [slideBead]
  exact congrArg some (rightEq E ((SameBits.zeros 1).cons _) (SameBits.refl _))

theorem fiveLeast (t : ℕ) (lo : 0<t) (hi : t<5) : iter step singleE t≠some singleE := by
  intro e
  have w := congrArg (Option.map (fun x : Frame => (x.1,x.2 0))) e
  have : t=1 ∨ t=2 ∨ t=3 ∨ t=4 := by omega
  rcases this with rfl|rfl|rfl|rfl <;> contradiction

theorem scanFar (s : S) (ok : s=F ∨ s=N ∨ s=E) (l : Bits) (n : ℕ) :
    ZeroStart.Path step (view ⟨s,l,[]⟩) (view ⟨s,pad (decide (s≠E)) n l,[]⟩) := by
  induction n generalizing l with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [←pad_append]
    apply ZeroStart.Path.trans _ (ih _)
    rcases ok with rfl|rfl|rfl <;> exact ⟨1,observed rfl⟩

theorem beadFar (l : Bits) (n : ℕ) :
    ZeroStart.Path step (view ⟨E,false::l,[true]⟩)
      (view ⟨E,false::pad false n l,[true]⟩) := by
  induction n generalizing l with
  | zero => exact ZeroStart.Path.refl _ _
  | succ n ih =>
    rw [←pad_append]
    exact (show ZeroStart.Path step _ _ from ⟨5,slideBead l⟩).trans (ih _)

theorem atPad (n i : ℕ) (l : Bits) :
    (pad false n l).getD (n+i) false = l.getD i false := by
  induction n with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [pad_s,show n+1+i=n+i+1 by omega]
    exact ih

theorem noMark (l : Bits) (h : ∀ i, l.getD i false=false) : SameBits l [] := by
  intro i
  rw [h]
  simp [List.getD]

theorem tailSmall {x : Frame} (u : Tail x) {b : ℕ}
    (bounded : ∀ y, ZeroStart.Path step x y → LeftBound y b) :
    x=emptyE ∨ x=singleE := by
  cases u with
  | scan s l ok =>
    by_cases ee : s=E
    · subst s
      left
      refine rightEq _ ?_ (SameBits.refl _)
      apply noMark
      intro i
      have w := bounded _ (scanFar E ok l b) (b+i) (by omega)
      exact (atPad b i l).symm.trans w
    · have w := bounded _ (scanFar s ok l (b+2)) b le_rfl
      rw [show decide (s≠E)=true from decide_eq_true ee] at w
      change (pad true (b+2) l).getD b false=false at w
      rw [ZeroStart.Glory.inside] at w
      contradiction
  | bead l =>
    right
    refine rightEq _ ?_ (SameBits.refl _)
    apply noMark
    intro i
    cases i with
    | zero => rfl
    | succ i =>
      have w := bounded _ (beadFar l b) (b+i+1) (by omega)
      exact (atPad b i l).symm.trans w

def Repeats (x : Frame) :=
  ∃ t u y, t<u ∧ iter step x t=some y ∧ iter step x u=some y

theorem repeatsIff (s : S) (l r : Bits) :
    Repeats (view ⟨s,l,r⟩) ↔
      ZeroStart.Path step (view ⟨s,l,r⟩) emptyE ∨ ZeroStart.Path step (view ⟨s,l,r⟩) singleE := by
  constructor
  · rintro ⟨t,u,y,lt,a,b⟩
    have w := allStates s l r
    cases h : predict l r s with
    | some d =>
      rw [h] at w
      have stop : Stops step (view ⟨s,l,r⟩) d := w
      obtain ⟨lo,bad⟩ := stop_split b stop
      have early := stop_join a bad
      rw [halting,h] at early
      have := Option.some.inj early
      omega
    | none =>
      rw [h] at w
      change Live _ at w
      rcases w with land|⟨z,p,tail⟩
      · exact ((safe land).2 _ _ _ lt a b).elim
      have bd : LeftBound (view ⟨s,l,r⟩) l.length := by
        intro j hj
        change l.getD j false=false
        simp [List.getD,List.getElem?_eq_none hj]
      have ub := repeatBound bd lt a b
      have tight (q : Frame) (v : ZeroStart.Path step z q) : LeftBound q (l.length+u) := by
        obtain ⟨k,g⟩ := p.trans v
        exact ub _ _ g
      rcases tailSmall tail tight with rfl|rfl
      · exact Or.inl p
      · exact Or.inr p
  · rintro (⟨t,a⟩|⟨t,a⟩)
    · exact ⟨t,t+1,emptyE,by omega,a,followed a (show iter step emptyE 1=some emptyE from emptyFixed)⟩
    · exact ⟨t,t+5,singleE,by omega,a,followed a singleFive⟩

end TM103.Stack
#print axioms TM103.Stack.repeatsIff
#print axioms TM103.Stack.fiveLeast
