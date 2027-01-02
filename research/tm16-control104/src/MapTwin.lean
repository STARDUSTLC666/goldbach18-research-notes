import MapTree
import StreamResult
/-! A second machine with identical control and directions for all time.
It inverts a temporary field to the right of G, restoring it on return. -/
set_option autoImplicit false
set_option maxHeartbeats 2800000
namespace QuickMap
open ZeroStart QuickStream

abbrev Q := Fin 16
def alt := recolor false true false
def small (z : QZ) := swing z.back z.fore (alt z.state (front z.fore))
def advance (x : X) : X :=
  let a := alt x.1 (x.2 0)
  (a.2.2,fun i =>
    let j := i + (if a.2.1 then 1 else -1)
    if j=0 then a.1 else x.2 j)

theorem smallStep (z : QZ) : advance (frame z)=frame (small z) := by
  rcases z with ⟨q,l,r⟩
  have c : cells l r 0 = front r := List.headD_eq_getD.symm
  simp only [advance,frame,c,small]
  cases alt q (front r) with
  | mk w p =>
    rcases p with ⟨d,q⟩
    cases d
    · exact Prod.ext rfl (funext (fun i => (move_l l r w i).symm))
    · exact Prod.ext rfl (funext (fun i => (move_r l r w i).symm))

def neutral (q : Q) := !(q==1 || q==7 || q==8 || q==11)
def packet (b : Bool) (k : ℕ) (r : Bits) := pad b k ((!b)::r)

inductive Twin : QZ → QZ → Prop where
  | base (q : Q) (l r : Bits) (h : neutral q=true) : Twin ⟨q,l,r⟩ ⟨q,l,r⟩
  | h (l r : Bits) (b : Bool) (k : ℕ) :
      Twin ⟨7,l,b::packet true k r⟩ ⟨7,l,b::packet false k r⟩
  | i (l r : Bits) (b : Bool) (k : ℕ) :
      Twin ⟨8,l,b::packet true k r⟩ ⟨8,l,b::packet false k r⟩
  | scan (q : Q) (l r : Bits) (k : ℕ) (s : q=1 ∨ q=11) :
      Twin ⟨q,l,packet true k r⟩ ⟨q,l,packet false k r⟩

theorem normal : ∀ (q : Q) (b : Bool), neutral q=true → ¬ (q=6 ∧ b=false) →
    table q b=alt q b ∧ neutral (table q b).2.2=true := by decide +kernel

theorem Twin.next {x y : QZ} (p : Twin x y) : Twin (tinyStep x) (small y) := by
  cases p with
  | base q l r h =>
    by_cases a : q=6 ∧ front r=false
    · obtain ⟨rfl,e⟩ := a
      unfold tinyStep small
      simp only [e]
      exact .h l.tail r.tail (front l) 0
    obtain ⟨e,b⟩ := normal q (front r) h a
    unfold tinyStep small
    simp only [←e]
    cases e' : table q (front r) with
    | mk w v =>
      rcases v with ⟨d,k⟩
      rw [e'] at b
      cases d <;> exact .base _ _ _ b
  | h l r b k =>
    have a (v : Bool) : packet v (k+1) r=v::packet v k r := pad_s _ _ _
    cases b
    · have g := Twin.i l.tail r (front l) (k+1)
      rw [a,a false] at g
      exact g
    · have g := Twin.h l.tail r (front l) (k+1)
      rw [a,a false] at g
      exact g
  | i l r b k =>
    cases b
    · exact .scan 1 (false::l) r k (.inl rfl)
    · exact .scan 11 (false::l) r k (.inr rfl)
  | scan q l r k s =>
    cases k with
    | zero =>
      rcases s with rfl|rfl
      · exact .base 10 (false::l) r rfl
      · exact .base 5 (false::l) r rfl
    | succ k =>
      unfold packet
      rw [pad_s true,pad_s false]
      rcases s with rfl|rfl
      · exact .scan 1 (true::l) r k (.inl rfl)
      · exact .scan 11 (true::l) r k (.inr rfl)

theorem Twin.same {x y : QZ} (p : Twin x y) :
    x.state=y.state ∧
    (table x.state (front x.fore)).2.1=(alt y.state (front y.fore)).2.1 ∧
    (x.state=12 → x=y) ∧ (y.state=12 → x=y) := by
  cases p with
  | base q l r h =>
    have u : ∀ (q : Q) (b : Bool), neutral q=true →
        (table q b).2.1=(alt q b).2.1 := by decide +kernel
    exact ⟨rfl,u q _ h,fun _ => rfl,fun _ => rfl⟩
  | h l r b k => cases b <;> exact ⟨rfl,rfl,(by intro z;cases z),(by intro z;cases z)⟩
  | i l r b k => cases b <;> exact ⟨rfl,rfl,(by intro z;cases z),(by intro z;cases z)⟩
  | scan q l r k s =>
    cases k with
    | zero => rcases s with rfl|rfl <;> exact ⟨rfl,rfl,(by intro z;cases z),(by intro z;cases z)⟩
    | succ k =>
      unfold packet
      rw [pad_s true,pad_s false]
      rcases s with rfl|rfl <;> exact ⟨rfl,rfl,(by intro z;cases z),(by intro z;cases z)⟩
end QuickMap
#print axioms QuickMap.Twin.next
#print axioms QuickMap.Twin.same
