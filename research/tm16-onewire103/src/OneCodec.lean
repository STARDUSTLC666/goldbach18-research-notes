import OneFrame
/-! Four independent one-bit observations. Each one suffices both to
detect events and to read every integer, in chronological order. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace QuickStream.Wire
open ZeroStart

structure Decoder where
  stream : Sig
  marker : Bits
  delay : Nat
  adjust : Nat
  small : delay ≤ 9
  low : adjust ≤ 1
  flags : ∀ t, sample stream t marker.length=marker ↔ alarm (trace (t+delay))
  values : ∀ t n, 4 ≤ n → trace t=output n → block stream (t+35) (n-adjust)

def parity : Decoder where
  stream := bit
  marker := [true,false,true]
  delay := 1
  adjust := 0
  small := by decide
  low := by decide
  flags := by
    intro t
    rw [←detects]
    change [bit t,bit (t+1),bit (t+2)]=[true,false,true] ↔ _
    simp only [mark,triple,List.cons.injEq,and_true]
  values := fun _ _ big e => (payload big e).1

def pen : Decoder :=
  ⟨ink,wInk,6,1,by decide,by decide,inkHeader,fun _ _ big e => (payload big e).2.2.1⟩
def motion : Decoder :=
  ⟨right,wHead,4,1,by decide,by decide,headHeader,fun _ _ big e => (payload big e).2.1⟩
def reader : Decoder :=
  ⟨readBit,wShort,0,1,by decide,by decide,shortHeader,fun _ _ big e => (payload big e).2.2.2⟩
def instantReader : Decoder :=
  ⟨readBit,wRead,9,1,by decide,by decide,readHeader,fun _ _ big e => (payload big e).2.2.2⟩

namespace Decoder

def eventAt (d : Decoder) (t : Nat) := sample d.stream t d.marker.length=d.marker
def packet (d : Decoder) (t n : Nat) :=
  d.eventAt t ∧ block d.stream (t+d.delay+35) (n-d.adjust) ∧ 4 ≤ n

theorem atEvent (d : Decoder) (t : Nat) (a : d.eventAt t) :
    ∃ n, BadEven n ∧ d.packet t n ∧ (n+1)^2+301 ≤ 2*(t+d.delay) ∧ n ≤ 2*t+4 := by
  obtain ⟨n,b,h,lim⟩ := decode ((d.flags t).mp a)
  have := d.small
  exact ⟨n,b,⟨a,d.values _ _ b.1 h,b.1⟩,lim,by nlinarith⟩

theorem packetIff (d : Decoder) (t n : Nat) (big : 4 ≤ n) :
    d.packet t n ↔ trace (t+d.delay)=output n := by
  constructor
  · rintro ⟨a,z,_⟩
    obtain ⟨m,b,e,_⟩ := decode ((d.flags t).mp a)
    have eq := uniqueBlock z (d.values _ _ b.1 e)
    have := d.low
    have := b.1
    rwa [show n=m by omega]
  intro e
  exact ⟨(d.flags t).mpr (by rw [e];exact outputAlarm _),d.values _ _ big e,big⟩

theorem exactPackets (d : Decoder) (n : Nat) :
    BadEven n ↔ ∃! t, d.packet t n := by
  constructor
  · intro b
    obtain ⟨t,e,u⟩ := (exactly n b.1).mp b
    have lo : d.delay ≤ t := by
      have := d.small
      by_contra! h
      have a : alarm (trace t) := by rw [e];exact outputAlarm _
      exact bootTime.2 t (by omega) a
    refine ⟨t-d.delay,(d.packetIff _ _ b.1).mpr (by rwa [Nat.sub_add_cancel lo]),?_⟩
    intro i p
    have := u _ ((d.packetIff i n b.1).mp p)
    omega
  rintro ⟨t,p,_⟩
  exact (sound p.2.2 ((d.packetIff t n p.2.2).mp p)).1

theorem ordered (d : Decoder) {t u n m : Nat}
    (a : d.packet t n) (b : d.packet u m) : t < u ↔ n < m := by
  have h := order a.2.2 b.2.2 ((d.packetIff _ _ a.2.2).mp a) ((d.packetIff _ _ b.2.2).mp b)
  omega

theorem anyEvent (d : Decoder) :
    (∃ t, d.eventAt t) ↔ ∃ n, BadEven n := by
  constructor
  · rintro ⟨t,a⟩
    obtain ⟨n,b,_⟩ := d.atEvent _ a
    exact ⟨n,b⟩
  rintro ⟨n,b⟩
  obtain ⟨t,p,_⟩ := (d.exactPackets n).mp b
  exact ⟨t,p.1⟩

end Decoder
end QuickStream.Wire
#print axioms QuickStream.Wire.Decoder.atEvent
#print axioms QuickStream.Wire.Decoder.exactPackets
#print axioms QuickStream.Wire.Decoder.ordered
#print axioms QuickStream.Wire.Decoder.anyEvent
