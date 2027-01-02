import Examples106
import Rows105
/-! Adapt the packet invariant of R104 MapTwin to partial tables.
Their row answers are identical, including the complete two stacks. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 20000
namespace Pair106
open ZeroStart Infer105 Infer105.Rows TM104.Switch
def member (c : Bool) : Table := fun q b =>
  match q.val with
  | 0 => some (true,true,if b then 2 else 0)
  | 1 => if b==c then some (false,true,10) else some (true,true,1)
  | 2 => if b then some (true,true,2) else some (false,false,12)
  | 3 => if b then some (true,false,14) else some (false,true,0)
  | 4 => if b then some (false,true,14) else some (false,false,9)
  | 5 => if b then some (true,false,12) else some (true,true,5)
  | 6 => if b then some (false,false,6) else some (c,false,7)
  | 7 => some (!c,false,if b then 7 else 8)
  | 8 => some (false,true,if b then 11 else 1)
  | 9 => some (false,true,if b then 14 else 9)
  | 10 => some (false,true,if b then 3 else 0)
  | 11 => if b==c then some (false,true,5) else some (true,true,11)
  | 12 => if b then some (true,false,6) else some (false,true,2)
  | 13 => if b then some (true,true,2) else none
  | 14 => if b then some (true,true,14) else some (true,false,15)
  | _ => some (false,false,if b then 13 else 4)

theorem agrees (b : Bool) : member b=R106.candidate false b false := by
  have p : ∀ c q r, member c q r=R106.candidate false c false q r := by decide +kernel
  exact funext fun q => funext (p b q)
def base := member false
def alt := member true

theorem origin : base=table 32 := by
  have h : ∀ (q : Fin 16) b, base q b=table 32 q b := by decide +kernel
  exact funext fun q => funext (h q)

def neutral (q : Fin 16) := !(q==1 || q==7 || q==8 || q==11)
def packet (b : Bool) (k : ℕ) (r : Bits) := pad b k ((!b)::r)

inductive Twin : Zip → Zip → Prop where
  | same (q : Fin 16) (l r : Bits) (h : neutral q=true) : Twin ⟨q,l,r⟩ ⟨q,l,r⟩
  | h (l r : Bits) (b : Bool) (k : ℕ) :
      Twin ⟨7,l,b::packet true k r⟩ ⟨7,l,b::packet false k r⟩
  | i (l r : Bits) (b : Bool) (k : ℕ) :
      Twin ⟨8,l,b::packet true k r⟩ ⟨8,l,b::packet false k r⟩
  | scan (q : Fin 16) (l r : Bits) (k : ℕ) (s : q=1 ∨ q=11) :
      Twin ⟨q,l,packet true k r⟩ ⟨q,l,packet false k r⟩

theorem normal : ∀ (q : Fin 16) (b : Bool), neutral q=true → ¬ (q=6 ∧ b=false) →
    base q b=alt q b ∧ (base q b).all (fun a => neutral a.2.2)=true := by decide +kernel

theorem Twin.next {x y : Zip} (p : Twin x y) {z : Zip} (go : tick base x=some z) :
    ∃ w, tick alt y=some w ∧ Twin z w := by
  cases p with
  | same q l r h =>
    by_cases a : q=6 ∧ front r=false
    · obtain ⟨rfl,e⟩ := a
      simp only [tick,e] at go ⊢
      cases go
      exact ⟨_,rfl,.h l.tail r.tail (front l) 0⟩
    obtain ⟨e,b⟩ := normal q (front r) h a
    simp only [tick,←e] at go ⊢
    cases g : base q (front r) with
    | none => rw [g] at go;contradiction
    | some v =>
      obtain ⟨w,d,k⟩ := v
      rw [g] at go b
      cases go
      cases d <;> exact ⟨_,rfl,.same _ _ _ b⟩
  | h l r b k =>
    have a (v : Bool) : packet v (k+1) r=v::packet v k r := pad_s _ _ _
    cases b
    · have g := Twin.i l.tail r (front l) (k+1)
      rw [a,a false] at g
      cases go
      exact ⟨_,rfl,g⟩
    · have g := Twin.h l.tail r (front l) (k+1)
      rw [a,a false] at g
      cases go
      exact ⟨_,rfl,g⟩
  | i l r b k =>
    cases b <;> cases go
    · exact ⟨_,rfl,.scan 1 (false::l) r k (.inl rfl)⟩
    · exact ⟨_,rfl,.scan 11 (false::l) r k (.inr rfl)⟩
  | scan q l r k s =>
    cases k with
    | zero =>
      rcases s with rfl|rfl <;> cases go
      · exact ⟨_,rfl,.same 10 (false::l) r rfl⟩
      · exact ⟨_,rfl,.same 5 (false::l) r rfl⟩
    | succ k =>
      unfold packet at go ⊢
      rw [pad_s true] at go
      rw [pad_s false]
      rcases s with rfl|rfl <;> cases go
      · exact ⟨_,rfl,.scan 1 (true::l) r k (.inl rfl)⟩
      · exact ⟨_,rfl,.scan 11 (true::l) r k (.inr rfl)⟩

theorem Twin.lock {x y : Zip} (h : Twin x y) :
    x.state=y.state ∧ (neutral x.state=true → x=y) ∧
    R106.mv (base x.state (front x.fore))=R106.mv (alt y.state (front y.fore)) := by
  cases h with
  | same q l r a =>
    have p : ∀ (s : Fin 16) (b : Bool), neutral s=true →
        R106.mv (base s b)=R106.mv (alt s b) := by decide +kernel
    exact ⟨rfl,fun _ => rfl,p _ _ a⟩
  | h l r b k => cases b <;> exact ⟨rfl,by intro h;contradiction,rfl⟩
  | i l r b k => cases b <;> exact ⟨rfl,by intro h;contradiction,rfl⟩
  | scan q l r k s =>
    cases k with
    | zero => rcases s with rfl|rfl <;> exact ⟨rfl,by intro h;contradiction,rfl⟩
    | succ k =>
      unfold packet
      rw [pad_s true,pad_s false]
      rcases s with rfl|rfl <;> exact ⟨rfl,by intro h;contradiction,rfl⟩

theorem Twin.run {x y : Zip} (h : Twin x y) {t : ℕ} {z : Zip}
    (p : iter (tick base) x t=some z) : ∃ w, iter (tick alt) y t=some w ∧ Twin z w := by
  induction t generalizing z with
  | zero => cases p; exact ⟨_,rfl,h⟩
  | succ t ih =>
    change (iter _ _ t).bind _=_ at p
    change ∃ w, (iter (tick alt) y t).bind (tick alt)=some w ∧ Twin z w
    cases g : iter (tick base) x t with
    | none => rw [g] at p;contradiction
    | some u =>
      rw [g] at p
      obtain ⟨v,r,c⟩ := ih g
      rw [r]
      exact c.next p

def launch (n : ℕ) := castZip 32 (TM104.Switch.start n 2)
theorem both (n : ℕ) (hn : 4≤n) :
    ∃ (b : Bool) (z : Zipper S) (t : ℕ), Answer n b z ∧
      n≤t+3 ∧ (b=true ↔ HasPair n) ∧ ∀ c,
        iter (tick (member c)) (launch n) t=some (castZip 32 z) := by
  obtain ⟨b,z,t,a,d,e,p⟩ := uniform n hn
  have startEq : Twin (launch n) (launch n) := .same _ _ _ rfl
  have g : iter (tick base) (launch n) t=some (castZip 32 z) := by
    rw [origin];exact p 32 (by decide)
  obtain ⟨w,r,f⟩ := startEq.run g
  have ok : neutral (castZip 32 z).state=true := by
    obtain ⟨l,s,rfl⟩ := (shape a).2
    cases b <;> rfl
  rw [←f.lock.2.1 ok] at r
  refine ⟨b,z,t,a,d,e,?_⟩
  rintro (_|_)
  · exact g
  · exact r
end Pair106
#print axioms Pair106.Twin.lock
#print axioms Pair106.both
