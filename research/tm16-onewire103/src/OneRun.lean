import OneWire
/-! A single binary output channel also carries a self-delimiting copy
of every reported integer. The scan begins 35 steps after the alarm. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace QuickStream.Wire
open ZeroStart

abbrev Sig := Nat → Bool
def action (x : X) := table x.1 (x.2 0)
def right (t : Nat) : Bool := (action (trace t)).2.1
def ink (t : Nat) : Bool := (action (trace t)).1
def readBit (t : Nat) : Bool := (trace t).2 0

def chunk (r : Bits) : QZ := ⟨12,[false,false,false],false::false::r⟩
def startScan (r : Bits) : QZ := ⟨2,[false,false,false,true,false,false],true::r⟩

theorem moveBy {t : Nat} {x y : QZ} (e : trace t=frame x) (d : Nat)
    (h : timer d x=y) : trace (t+d)=frame y :=
  Deletion.jump e h

theorem path35 {t : Nat} {r : Bits} (e : trace t=frame (chunk r)) :
    trace (t+35)=frame (startScan r) := by
  let u1 : QZ := ⟨2,[false,false,false,false],false::r⟩
  let u2 : QZ := ⟨0,[false,false,false],false::false::r⟩
  let u3 : QZ := ⟨5,[false,false],false::true::false::r⟩
  let u4 : QZ := ⟨5,[true,false,false],true::false::r⟩
  let u5 : QZ := ⟨12,[false,false],true::true::false::r⟩
  let u6 : QZ := ⟨6,[false],false::true::true::false::r⟩
  let u7 : QZ := ⟨7,[],false::false::true::true::false::r⟩
  let u8 : QZ := ⟨8,[],false::true::false::true::true::false::r⟩
  let u9 : QZ := ⟨1,[false],true::false::true::true::false::r⟩
  let u10 : QZ := ⟨1,[true,false],false::true::true::false::r⟩
  let u11 : QZ := ⟨10,[false,true,false],true::true::false::r⟩
  let u12 : QZ := ⟨3,[false,false,true,false],true::false::r⟩
  let u13 : QZ := ⟨14,[false,true,false],false::true::false::r⟩
  let u14 : QZ := ⟨15,[true,false],false::true::true::false::r⟩
  let u15 : QZ := ⟨4,[false],true::false::true::true::false::r⟩
  let u16 : QZ := ⟨14,[false,false],false::true::true::false::r⟩
  let u17 : QZ := ⟨15,[false],false::true::true::true::false::r⟩
  let u18 : QZ := ⟨4,[],false::false::true::true::true::false::r⟩
  let u19 : QZ := ⟨9,[],false::false::false::true::true::true::false::r⟩
  let u20 : QZ := ⟨9,[false],false::false::true::true::true::false::r⟩
  let u21 : QZ := ⟨9,[false,false],false::true::true::true::false::r⟩
  let u22 : QZ := ⟨9,[false,false,false],true::true::true::false::r⟩
  let u23 : QZ := ⟨14,[false,false,false,false],true::true::false::r⟩
  let u24 : QZ := ⟨14,[true,false,false,false,false],true::false::r⟩
  let u25 : QZ := ⟨14,[true,true,false,false,false,false],false::r⟩
  let u26 : QZ := ⟨15,[true,false,false,false,false],true::true::r⟩
  let u27 : QZ := ⟨12,[false,false,false,false],true::false::true::r⟩
  let u28 : QZ := ⟨6,[false,false,false],false::true::false::true::r⟩
  let u29 : QZ := ⟨7,[false,false],false::false::true::false::true::r⟩
  let u30 : QZ := ⟨8,[false],false::true::false::true::false::true::r⟩
  let u31 : QZ := ⟨1,[false,false],true::false::true::false::true::r⟩
  let u32 : QZ := ⟨1,[true,false,false],false::true::false::true::r⟩
  let u33 : QZ := ⟨10,[false,true,false,false],true::false::true::r⟩
  let u34 : QZ := ⟨3,[false,false,true,false,false],false::true::r⟩
  have h1 : trace (t+1)=frame u1 := moveBy e 1 rfl
  have h2 : trace (t+2)=frame u2 := moveBy h1 1 rfl
  have h3 : trace (t+3)=frame u3 := moveBy h2 1 rfl
  have h4 : trace (t+4)=frame u4 := moveBy h3 1 rfl
  have h5 : trace (t+5)=frame u5 := moveBy h4 1 rfl
  have h6 : trace (t+6)=frame u6 := moveBy h5 1 rfl
  have h7 : trace (t+7)=frame u7 := moveBy h6 1 rfl
  have h8 : trace (t+8)=frame u8 := moveBy h7 1 rfl
  have h9 : trace (t+9)=frame u9 := moveBy h8 1 rfl
  have h10 : trace (t+10)=frame u10 := moveBy h9 1 rfl
  have h11 : trace (t+11)=frame u11 := moveBy h10 1 rfl
  have h12 : trace (t+12)=frame u12 := moveBy h11 1 rfl
  have h13 : trace (t+13)=frame u13 := moveBy h12 1 rfl
  have h14 : trace (t+14)=frame u14 := moveBy h13 1 rfl
  have h15 : trace (t+15)=frame u15 := moveBy h14 1 rfl
  have h16 : trace (t+16)=frame u16 := moveBy h15 1 rfl
  have h17 : trace (t+17)=frame u17 := moveBy h16 1 rfl
  have h18 : trace (t+18)=frame u18 := moveBy h17 1 rfl
  have h19 : trace (t+19)=frame u19 := moveBy h18 1 rfl
  have h20 : trace (t+20)=frame u20 := moveBy h19 1 rfl
  have h21 : trace (t+21)=frame u21 := moveBy h20 1 rfl
  have h22 : trace (t+22)=frame u22 := moveBy h21 1 rfl
  have h23 : trace (t+23)=frame u23 := moveBy h22 1 rfl
  have h24 : trace (t+24)=frame u24 := moveBy h23 1 rfl
  have h25 : trace (t+25)=frame u25 := moveBy h24 1 rfl
  have h26 : trace (t+26)=frame u26 := moveBy h25 1 rfl
  have h27 : trace (t+27)=frame u27 := moveBy h26 1 rfl
  have h28 : trace (t+28)=frame u28 := moveBy h27 1 rfl
  have h29 : trace (t+29)=frame u29 := moveBy h28 1 rfl
  have h30 : trace (t+30)=frame u30 := moveBy h29 1 rfl
  have h31 : trace (t+31)=frame u31 := moveBy h30 1 rfl
  have h32 : trace (t+32)=frame u32 := moveBy h31 1 rfl
  have h33 : trace (t+33)=frame u33 := moveBy h32 1 rfl
  have h34 : trace (t+34)=frame u34 := moveBy h33 1 rfl
  exact moveBy h34 1 rfl

theorem eventChunk {t n : Nat} (big : 4 ≤ n) (e : trace t=output n) :
    trace t=frame (chunk (pad true (n-3+1) [false,false,false])) :=
  e.trans (shape n big).symm

def block (s : Sig) (t n : Nat) := (∀ j, j < n → s (t+j)=true) ∧ s (t+n)=false

theorem uniqueBlock {s : Sig} {t m n : Nat} (a : block s t m) (b : block s t n) :
    m=n := by
  rcases lt_trichotomy m n with h|h|h
  · have e := b.1 m h
    rw [a.2] at e
    contradiction
  · exact h
  have e := a.1 n h
  rw [b.2] at e
  contradiction

theorem scan {t : Nat} (k : Nat) (l r : Bits)
    (e : trace t=frame ⟨2,l,pad true k (false::r)⟩) :
    block bit t (k+1) ∧ block right t k ∧ block ink t k ∧ block readBit t k := by
  have sn : ∀ i, i ≤ k →
      trace (t+i)=frame ⟨2,pad true i l,pad true (k-i) (false::r)⟩ := by
    intro i
    induction i with
    | zero => intro;rw [Nat.sub_zero];exact e
    | succ i ih =>
      intro h
      have a := ih (by omega)
      rw [show k-i=k-(i+1)+1 by omega,pad_s true (k-(i+1))] at a
      rw [pad_s true i]
      exact moveBy a 1 rfl
  have endAt := sn k le_rfl
  rw [Nat.sub_self] at endAt
  have last : bit (t+(k+1))=false := by
    rw [bitAt,←Nat.add_assoc,next,endAt]
    rfl
  have middle (j : Nat) (h : j < k) : right (t+j)=true ∧ ink (t+j)=true ∧
      readBit (t+j)=true := by
    have a := sn j (by omega)
    rw [show k-j=k-j-1+1 by omega,pad_s true (k-j-1)] at a
    unfold right ink readBit
    rw [a]
    exact ⟨rfl,rfl,rfl⟩
  refine ⟨⟨?_,last⟩,⟨fun j h => (middle j h).1,?_⟩,
    ⟨fun j h => (middle j h).2.1,?_⟩,⟨fun j h => (middle j h).2.2,?_⟩⟩
  · intro j h
    rw [bitAt,sn j (by omega)]
    rfl
  · unfold right;rw [endAt];rfl
  · unfold ink;rw [endAt];rfl
  · unfold readBit;rw [endAt];rfl

theorem payload {t n : Nat} (big : 4 ≤ n) (e : trace t=output n) :
    block bit (t+35) n ∧ block right (t+35) (n-1) ∧
    block ink (t+35) (n-1) ∧ block readBit (t+35) (n-1) := by
  have h := path35 (eventChunk big e)
  have s : trace (t+35)=frame
      ⟨2,[false,false,false,true,false,false],pad true (n-1) [false,false,false]⟩ := by
    rw [show n-1=n-3+1+1 by omega,pad_s true (n-3+1)]
    exact h
  have a := scan (n-1) _ [false,false] s
  rwa [Nat.sub_add_cancel (show 1 ≤ n by omega)] at a

def readsOut (t n : Nat) := mark t ∧ block bit (t+36) n

theorem readsOutIff (t n : Nat) (big : 4 ≤ n) : readsOut t n ↔ trace (t+1)=output n := by
  constructor
  · rintro ⟨m,c⟩
    obtain ⟨u,b,e,_⟩ := decode ((detects t).mp m)
    have eq := uniqueBlock c (payload b.1 e).1
    rwa [eq]
  intro e
  refine ⟨(detects _).mpr ?_,(payload big e).1⟩
  rw [e]
  exact outputAlarm _

theorem enumerates (n : Nat) (big : 4 ≤ n) :
    BadEven n ↔ ∃! t, readsOut t n := by
  rw [exactly n big]
  constructor
  · rintro ⟨_|t,h,u⟩
    · exact False.elim (bootTime.2 0 (by decide) (by change alarm (trace 0);rw [h];exact outputAlarm _))
    exact ⟨t,(readsOutIff _ _ big).mpr h,fun i e => Nat.succ.inj (u _ ((readsOutIff _ _ big).mp e))⟩
  rintro ⟨t,h,u⟩
  refine ⟨_,(readsOutIff _ _ big).mp h,?_⟩
  rintro (_|i) e
  · exact False.elim (bootTime.2 0 (by decide) (by change alarm (trace 0);rw [e];exact outputAlarm _))
  exact congrArg Nat.succ (u _ ((readsOutIff _ _ big).mpr e))

end QuickStream.Wire
#print axioms QuickStream.Wire.payload
#print axioms QuickStream.Wire.readsOutIff
#print axioms QuickStream.Wire.enumerates
