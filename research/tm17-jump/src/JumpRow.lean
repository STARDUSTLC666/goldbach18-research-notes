import JumpCycle
/-! All failed candidates keep the largest possible left summand.
At a positive answer ten variants can halt in O while retaining the
two summands. A failed row enters a cycle on a single unary block. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
namespace TM17.Jump
open Turn (point)
variable (j : Variant) (f : Free) {n p q : ℕ}

def Witness (n p a b : ℕ) := a≤p ∧ a.Prime ∧ b.Prime ∧ a+b=n

theorem odd {a b : ℕ} (big : 6≤n) (ev : 2∣n) (h : Witness n p a b) :
    3≤a ∧ 3≤b ∧ a%2=1 ∧ b%2=1 := by
  have pos := h.2.1.two_le
  have pos' := h.2.2.1.two_le
  have eq := h.2.2.2
  have x := (Nat.prime_def_lt'.mp h.2.1).2 2 (by omega)
  have y := (Nat.prime_def_lt'.mp h.2.2.1).2 2 (by omega)
  omega

/-- Search result at the first entry to O0 or the short final candidate. -/
def Result (j : Variant) (f : Free) (n p : ℕ) (x : Tape 17) (l r : Bits) : Prop :=
  (∃ a b, Witness n p a b ∧ (∀ u v, Witness n p u v → u≤a) ∧
    Run (table j f) x (success a b l r)) ∨
  ((∀ a b, ¬Witness n p a b) ∧ Run (table j f) x (pair 1 (n-1) l r))

theorem transfer {u : ℕ} {x y : Tape 17} {l r : Bits}
    (go : Run (table j f) x y) (le : u≤p)
    (retain : ∀ a b, Witness n p a b → a≤u)
    (h : Result j f n u y l r) : Result j f n p x l r := by
  have keep (a b : ℕ) (w : Witness n p a b) : Witness n u a b := ⟨retain a b w,w.2⟩
  rcases h with ⟨a,b,w,m,g⟩ | ⟨miss,g⟩
  · exact .inl ⟨a,b,⟨w.1.trans le,w.2⟩,fun c d e => m c d (keep c d e),go.trans g⟩
  exact .inr ⟨fun a b w => miss a b (keep a b w),go.trans g⟩

theorem row (big : 6≤n) (ev : 2∣n) (sum : p+q=n) (hp : 1≤p)
    (hq : 3≤q) (limit : p=2 → width j=1) (l r : Bits) :
    Result j f n p (pair p q l r) l r := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    by_cases endp : p=1
    · refine .inr ⟨?_,?_⟩
      · intro a b w
        have := (odd big ev w).1
        have := w.1
        omega
      · rw [show n-1=q by omega,endp]
        exact Run.refl _
    have atPoint := start j f (p:=p) (by omega) q l r
    by_cases left : p.Prime
    · by_cases right : q.Prime
      · exact .inl ⟨p,q,⟨le_rfl,left,right,sum⟩,fun _ _ w => w.1,
          Run.ofGo (atPoint.plus (done j f left right l r))⟩
      have shift := compositeRight j f (by omega) left (by omega) right l r
      have order : width j=1 ∨ width j=2 := by unfold width;split <;> simp
      have no4 : p≠4 := fun h => (show ¬Nat.Prime 4 by decide) (h ▸ left)
      have next := ih (p-width j) (by omega) (q:=q+width j) (by omega)
        (by omega) (by omega) (by omega)
      refine transfer j f (Run.ofGo (atPoint.plus shift)) (by omega) ?_ next
      intro a b w
      have lo := w.1
      have eq := w.2.2.2
      have ne : a≠p := by
        intro h
        exact right ((show b=q by omega) ▸ w.2.2.1)
      have aodd := (odd big ev w).2.2.1
      have peven := (Nat.prime_def_lt'.mp left).2 2 (by omega)
      omega
    have ge : 4≤p := by
      have ne2 : p≠2 := fun h => left (h.symm ▸ (show Nat.Prime 2 by decide))
      have ne3 : p≠3 := fun h => left (h.symm ▸ (show Nat.Prime 3 by decide))
      omega
    have shift := compositeLeft j f (by omega) left q l r
    have next := ih (p-1) (by omega) (q:=q+1) (by omega) (by omega) (by omega) (by omega)
    refine transfer j f (Run.ofGo (atPoint.plus shift)) (by omega) ?_ next
    intro a b w
    have le := w.1
    have ne : a≠p := fun h => left (h ▸ w.2.1)
    omega

def input (n : ℕ) (l r : Bits) := pair (n-3) 3 l r
def decomposes (n : ℕ) := ∃ a b, a.Prime ∧ b.Prime ∧ a+b=n

theorem search (big : 6≤n) (ev : 2∣n) (l r : Bits) :
    Result j f n (n-3) (input n l r) l r :=
  row j f big ev (by omega) (by omega) (by omega) (by omega) l r

theorem contrast (free : j.val<10) (big : 6≤n) (ev : 2∣n) (l r : Bits) :
    Halts (table j none) (view (input n l r)) ↔ decomposes n := by
  rcases search j none big ev l r with ⟨a,b,w,_,t,g⟩ | ⟨miss,h⟩
  · exact iff_of_true ⟨t,_,iterate_sound g,stop j free a b l r⟩ ⟨a,b,w.2⟩
  refine iff_of_false (loops j none (by omega) l r h) ?_
  rintro ⟨a,b,ha,hb,sum⟩
  have hi := (odd (p:=a) big ev (a:=a) (b:=b) ⟨le_rfl,ha,hb,sum⟩).2.1
  exact miss a b ⟨by omega,ha,hb,sum⟩

end TM17.Jump
#print axioms TM17.Jump.row
#print axioms TM17.Jump.search
#print axioms TM17.Jump.contrast
