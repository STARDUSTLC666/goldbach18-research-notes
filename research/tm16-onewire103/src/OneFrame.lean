import OneRun
import OneCert
/-! Markers read on the ordinary read, write and head-direction lines,
with no observation of the internal control state. -/
set_option autoImplicit false
set_option maxHeartbeats 4300000
namespace QuickStream.Wire
open ZeroStart

def sample (s : Sig) (t : Nat) : Nat → Bits
  | 0 => []
  | n+1 => s t :: sample s (t+1) n

theorem project (c : Channel) (s : Sig) (h : ∀ t, c (point t)=s t) (t n : Nat) :
    (window t n).map c=sample s t n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih =>
    rw [window,sample,List.map_cons,h,ih]

theorem inkHeader (t : Nat) :
    sample ink t 7=wInk ↔ alarm (trace (t+6)) := by
  cases t with
  | zero =>
    have h : ink 0=true := rfl
    rw [sample,h]
    exact iff_of_false (fun e => by cases e) (bootTime.2 6 (by decide))
  | succ t =>
    have a := useCheck inkCert t
    change ((List.map wr (window (t+1) 7)==wInk)==event (window t 8) 6)=true at a
    rw [beq_iff_eq,project wr ink (fun _ => rfl)] at a
    rw [← eventIff t 8 6 (by decide),←a,beq_iff_eq]

theorem headHeader (t : Nat) :
    sample right t 8=wHead ↔ alarm (trace (t+4)) := by
  cases t with
  | zero =>
    have h : right 0=false := rfl
    rw [sample,h]
    exact iff_of_false (fun e => by cases e) (bootTime.2 4 (by decide))
  | succ t =>
    have a := useCheck headCert t
    change ((List.map mv (window (t+1) 8)==wHead)==event (window t 9) 4)=true at a
    rw [beq_iff_eq,project mv right (fun _ => rfl)] at a
    rw [←eventIff t 9 4 (by decide),←a,beq_iff_eq]

theorem readHeader (t : Nat) :
    sample readBit t 10=wRead ↔ alarm (trace (t+9)) := by
  have a := useCheck readCert t
  unfold readTest at a
  rw [beq_iff_eq,project rd readBit (fun _ => rfl)] at a
  rw [←eventIff t 10 8 (by decide),←a,beq_iff_eq]

theorem firstReads (t : Nat) (smallT : t < 4) :
    sample readBit t 8 ≠ wShort := by
  have r0 : readBit 2=true := rfl
  have r1 : readBit 3=true := rfl
  interval_cases t
  · change readBit 0::readBit 1::readBit 2::sample readBit 3 5≠_
    rw [r0]
    intro h;cases h
  · change readBit 1::readBit 2::sample readBit 3 6≠_
    rw [r0]
    intro h;cases h
  · rw [sample,r0]
    intro h;cases h
  · rw [sample,r1]
    intro h;cases h

theorem sampleChunk (t : Nat) {z : Bits} (e : trace t=frame (chunk z)) :
    sample readBit t 8=wShort := by
  let u1 : QZ := ⟨2,[false,false,false,false],false::z⟩
  let u2 : QZ := ⟨0,[false,false,false],false::false::z⟩
  let u3 : QZ := ⟨5,[false,false],false::true::false::z⟩
  let u4 : QZ := ⟨5,[true,false,false],true::false::z⟩
  let u5 : QZ := ⟨12,[false,false],true::true::false::z⟩
  let u6 : QZ := ⟨6,[false],false::true::true::false::z⟩
  let u7 : QZ := ⟨7,[],false::false::true::true::false::z⟩
  have h1 : trace (t+1)=frame u1 := moveBy e 1 rfl
  have h2 : trace (t+2)=frame u2 := moveBy h1 1 rfl
  have h3 : trace (t+3)=frame u3 := moveBy h2 1 rfl
  have h4 : trace (t+4)=frame u4 := moveBy h3 1 rfl
  have h5 : trace (t+5)=frame u5 := moveBy h4 1 rfl
  have h6 : trace (t+6)=frame u6 := moveBy h5 1 rfl
  have h7 : trace (t+7)=frame u7 := moveBy h6 1 rfl
  change [readBit (t),readBit (t+1),readBit (t+2),readBit (t+3),readBit (t+4),
    readBit (t+5),readBit (t+6),readBit (t+7)]=wShort
  unfold readBit
  rw [e,h1,h2,h3,h4,h5,h6,h7]
  rfl

theorem shortHeader (t : Nat) : sample readBit t 8=wShort ↔ alarm (trace t) := by
  constructor
  · intro h
    by_cases a : t<4
    · exact False.elim (firstReads _ a h)
    obtain ⟨j,rfl⟩ : ∃ j, t=j+4 := ⟨t-4,by omega⟩
    have v := useCheck shortCert j
    change (!(List.map rd (window (j+4) 8)==wShort) || event (window j 12) 3)=true at v
    rw [project rd readBit (fun _ => rfl),h] at v
    apply (eventIff j 12 3 (by decide)).mp
    simpa using v
  intro h
  obtain ⟨n,b,e,_⟩ := decode h
  exact sampleChunk t (eventChunk b.1 e)

end QuickStream.Wire
#print axioms QuickStream.Wire.inkHeader
#print axioms QuickStream.Wire.headHeader
#print axioms QuickStream.Wire.readHeader
#print axioms QuickStream.Wire.shortHeader
