import OneFrame
/-! Witnesses for short-window collisions. Every short observation
around an alarm is also possible before step 433. -/
set_option autoImplicit false
set_option maxHeartbeats 7300000
set_option maxRecDepth 8192
namespace QuickStream.Wire
open ZeroStart

def localLetters : Nat → QZ → List Letter
  | 0,_ => []
  | n+1,z => (z.state,front z.fore)::localLetters n (tinyStep z)

theorem localWord (t n : Nat) (z : QZ) (h : trace t=frame z) :
    window t n=localLetters n z := by
  induction n generalizing t z with
  | zero => rfl
  | succ n ih =>
    have hp : point t=(z.state,front z.fore) := by
      unfold point
      rw [h]
      exact Prod.ext rfl List.headD_eq_getD.symm
    rw [window,localLetters,hp,ih _ _ (moveBy h 1 rfl)]
    rfl

def Copies (s : Sig) (n : Nat) (w : Bits) :=
  ∀ i, i+n ≤ 13 → ∃ u, u ≤ 426 ∧ sample s u n=(w.drop i).take n
def w8 : QZ := ⟨1,[true,false],[false,true,true]⟩
def w18 : QZ := ⟨9,[false],[false,false,true,true,true]⟩
def w39 : QZ := ⟨1,[false,true,false,false],[true,false,true,false]⟩
def w40 : QZ := ⟨1,[true,false,true,false,false],[false,true,false]⟩
def w41 : QZ := ⟨10,[false,true,false,true,false,false],[true,false]⟩
def w43 : QZ := ⟨2,[false,false,false,true,false,true,false,false],[]⟩
def w44 : QZ := ⟨0,[false,false,true,false,true,false,false],[false,false]⟩
def w144 : QZ := ⟨14,[false,true,true,true,true,true,false],[false,true,false]⟩
def w145 : QZ := ⟨15,[true,true,true,true,true,false],[false,true,true,false]⟩
def w146 : QZ := ⟨4,[true,true,true,true,false],[true,false,true,true,false]⟩
def w182 : QZ := ⟨1,[false,false],[true,false,false,false,false,false,true,false,true]⟩
def w189 : QZ := ⟨2,[true,true,true,true,false,false,true,false,false],[false,true]⟩
def w196 : QZ := ⟨8,[false,false],[true,true,false,false,false,false,true,false,true]⟩
def w202 : QZ := ⟨5,[true,true,true,false,true,false,false,false],[true,false,true]⟩
def w203 : QZ := ⟨12,[true,true,false,true,false,false,false],[true,true,false,true]⟩
def w204 : QZ := ⟨6,[true,false,true,false,false,false],[true,true,true,false,true]⟩
def w210 : QZ := ⟨1,[false,false],[true,true,false,false,false,true,true,false,true]⟩
def w217 : QZ := ⟨2,[true,true,true,false,false,true,true,false,false],[false,true]⟩
def w224 : QZ := ⟨11,[false,true,false,false],[true,false,false,false,true,false,true]⟩
def w231 : QZ := ⟨6,[true,false,true,false,false],[false,false,true,true,false,true]⟩
def w238 : QZ := ⟨5,[false,true,true,false,false,false],[false,true,true,false,true]⟩
def w245 : QZ := ⟨8,[false],[false,true,true,true,false,true,true,true,false,true]⟩
def w252 : QZ := ⟨14,[false,true,true,true,false,false],[false,true,true,false,true]⟩
def w259 : QZ := ⟨15,[true,false,false],[false,true,true,true,true,true,false,true]⟩
def w266 : QZ := ⟨9,[false,false],[false,true,true,true,true,true,true,false,true]⟩
def w273 : QZ := ⟨14,[true,true,true,true,true,false,false,false,false],[false,true]⟩
def w280 : QZ := ⟨7,[false,false],[false,false,false,false,false,true,false,true,true]⟩
def w287 : QZ := ⟨13,[true,true,false,false,true,false,false],[true,false,true,true]⟩
def w294 : QZ := ⟨8,[false,false],[true,true,false,false,false,true,false,true,true]⟩
def w301 : QZ := ⟨6,[false,true,false,false,false],[true,true,true,false,true,true]⟩
def w308 : QZ := ⟨1,[true,true,false,false],[false,false,true,true,false,true,true]⟩
def w315 : QZ := ⟨6,[false,true,true,false,false],[false,false,true,false,true,true]⟩
def w322 : QZ := ⟨12,[false,true,false,true,false,false],[true,true,false,true,true]⟩
def w329 : QZ := ⟨11,[true,true,false,false,false],[false,true,true,false,true,true]⟩
def w336 : QZ := ⟨6,[false,true,true,false,false,false],[true,true,false,true,true]⟩
def w343 : QZ := ⟨1,[true,false,false],[true,true,false,false,true,false,true,true]⟩
def w350 : QZ := ⟨6,[false,true,true,true,false,false],[false,true,false,true,true]⟩
def w357 : QZ := ⟨2,[false,true,false,true,true,false,false],[true,false,true,true]⟩
def w364 : QZ := ⟨11,[false,true,false,false],[true,true,false,true,false,true,true]⟩
def w371 : QZ := ⟨0,[false,true,true,false,true,false,false],[true,false,true,true]⟩
def w378 : QZ := ⟨11,[true,false,false,false],[true,true,false,true,false,true,true]⟩
def w385 : QZ := ⟨0,[false,true,true,true,false,false,false],[true,false,true,true]⟩
def w392 : QZ := ⟨1,[false,false],[true,true,true,true,false,true,false,true,true]⟩
def w399 : QZ := ⟨2,[false,false,false,true,true,true,true,false,false],[true,true]⟩
def w406 : QZ := ⟨8,[true,true,true,true,false,false],[false,true,false,false,true,false]⟩
def w413 : QZ := ⟨6,[false,true,false,true,true,true,true,false,false],[false,true,false]⟩
def w420 : QZ := ⟨2,[false,true,false,false,true,true,true,true,false,false],[true,false]⟩
def w426 : QZ := ⟨8,[true,true,true,true,false,false],[false,true,true,false,true,false]⟩
def w427 : QZ := ⟨1,[false,true,true,true,true,false,false],[true,true,false,true,false]⟩
def w434 : QZ := ⟨5,[false,true,true,false,true,true,true,true,false,false],[false,true,false]⟩
def rWord : Bits := [false,false,true,true,false,true,false,false,false,false,true,true,false]
def wWord : Bits := [false,false,false,true,true,false,false,false,true,true,true,true,false]
def dWord : Bits := [true,true,true,true,false,false,true,false,false,true,false,false,false]

theorem earlyRun : Copies readBit 7 rWord ∧ Copies ink 6 wWord ∧ Copies right 7 dWord := by
  have e0 : trace 0=frame z0 := by
    change start=frame z0
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [frame,z0,cells,start]
  have e7 : trace 7=frame z7 := moveBy e0 7 rfl
  have e8 : trace 8=frame w8 := moveBy e7 1 rfl
  have e14 : trace 14=frame z14 := moveBy e8 6 rfl
  have e18 : trace 18=frame w18 := moveBy e14 4 rfl
  have e21 : trace 21=frame z21 := moveBy e18 3 rfl
  have e28 : trace 28=frame z28 := moveBy e21 7 rfl
  have e35 : trace 35=frame z35 := moveBy e28 7 rfl
  have e39 : trace 39=frame w39 := moveBy e35 4 rfl
  have e40 : trace 40=frame w40 := moveBy e39 1 rfl
  have e41 : trace 41=frame w41 := moveBy e40 1 rfl
  have e42 : trace 42=frame z42 := moveBy e41 1 rfl
  have e43 : trace 43=frame w43 := moveBy e42 1 rfl
  have e44 : trace 44=frame w44 := moveBy e43 1 rfl
  have e49 : trace 49=frame z49 := moveBy e44 5 rfl
  have e56 : trace 56=frame z56 := moveBy e49 7 rfl
  have e63 : trace 63=frame z63 := moveBy e56 7 rfl
  have e70 : trace 70=frame z70 := moveBy e63 7 rfl
  have e77 : trace 77=frame z77 := moveBy e70 7 rfl
  have e84 : trace 84=frame z84 := moveBy e77 7 rfl
  have e91 : trace 91=frame z91 := moveBy e84 7 rfl
  have e98 : trace 98=frame z98 := moveBy e91 7 rfl
  have e105 : trace 105=frame z105 := moveBy e98 7 rfl
  have e112 : trace 112=frame z112 := moveBy e105 7 rfl
  have e119 : trace 119=frame z119 := moveBy e112 7 rfl
  have e126 : trace 126=frame z126 := moveBy e119 7 rfl
  have e133 : trace 133=frame z133 := moveBy e126 7 rfl
  have e140 : trace 140=frame z140 := moveBy e133 7 rfl
  have e144 : trace 144=frame w144 := moveBy e140 4 rfl
  have e145 : trace 145=frame w145 := moveBy e144 1 rfl
  have e146 : trace 146=frame w146 := moveBy e145 1 rfl
  have e147 : trace 147=frame z147 := moveBy e146 1 rfl
  have e154 : trace 154=frame z154 := moveBy e147 7 rfl
  have e161 : trace 161=frame z161 := moveBy e154 7 rfl
  have e168 : trace 168=frame z168 := moveBy e161 7 rfl
  have e175 : trace 175=frame z175 := moveBy e168 7 rfl
  have e182 : trace 182=frame w182 := moveBy e175 7 rfl
  have e189 : trace 189=frame w189 := moveBy e182 7 rfl
  have e196 : trace 196=frame w196 := moveBy e189 7 rfl
  have e202 : trace 202=frame w202 := moveBy e196 6 rfl
  have e203 : trace 203=frame w203 := moveBy e202 1 rfl
  have e204 : trace 204=frame w204 := moveBy e203 1 rfl
  have e210 : trace 210=frame w210 := moveBy e204 6 rfl
  have e217 : trace 217=frame w217 := moveBy e210 7 rfl
  have e224 : trace 224=frame w224 := moveBy e217 7 rfl
  have e231 : trace 231=frame w231 := moveBy e224 7 rfl
  have e238 : trace 238=frame w238 := moveBy e231 7 rfl
  have e245 : trace 245=frame w245 := moveBy e238 7 rfl
  have e252 : trace 252=frame w252 := moveBy e245 7 rfl
  have e259 : trace 259=frame w259 := moveBy e252 7 rfl
  have e266 : trace 266=frame w266 := moveBy e259 7 rfl
  have e273 : trace 273=frame w273 := moveBy e266 7 rfl
  have e280 : trace 280=frame w280 := moveBy e273 7 rfl
  have e287 : trace 287=frame w287 := moveBy e280 7 rfl
  have e294 : trace 294=frame w294 := moveBy e287 7 rfl
  have e301 : trace 301=frame w301 := moveBy e294 7 rfl
  have e308 : trace 308=frame w308 := moveBy e301 7 rfl
  have e315 : trace 315=frame w315 := moveBy e308 7 rfl
  have e322 : trace 322=frame w322 := moveBy e315 7 rfl
  have e329 : trace 329=frame w329 := moveBy e322 7 rfl
  have e336 : trace 336=frame w336 := moveBy e329 7 rfl
  have e343 : trace 343=frame w343 := moveBy e336 7 rfl
  have e350 : trace 350=frame w350 := moveBy e343 7 rfl
  have e357 : trace 357=frame w357 := moveBy e350 7 rfl
  have e364 : trace 364=frame w364 := moveBy e357 7 rfl
  have e371 : trace 371=frame w371 := moveBy e364 7 rfl
  have e378 : trace 378=frame w378 := moveBy e371 7 rfl
  have e385 : trace 385=frame w385 := moveBy e378 7 rfl
  have e392 : trace 392=frame w392 := moveBy e385 7 rfl
  have e399 : trace 399=frame w399 := moveBy e392 7 rfl
  have e406 : trace 406=frame w406 := moveBy e399 7 rfl
  have e413 : trace 413=frame w413 := moveBy e406 7 rfl
  have e420 : trace 420=frame w420 := moveBy e413 7 rfl
  have e426 : trace 426=frame w426 := moveBy e420 6 rfl
  refine ⟨?_,?_,?_⟩
  · intro i lt
    have hi : i < 7 := by omega
    interval_cases i
    · refine ⟨44,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e44]
      rfl
    · refine ⟨426,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e426]
      rfl
    · refine ⟨119,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e119]
      rfl
    · refine ⟨39,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e39]
      rfl
    · refine ⟨40,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e40]
      rfl
    · refine ⟨41,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e41]
      rfl
    · refine ⟨42,by decide,?_⟩
      rw [←project rd readBit (fun _ => rfl),localWord _ _ _ e42]
      rfl
  · intro i lt
    have hi : i < 8 := by omega
    interval_cases i
    · refine ⟨204,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e204]
      rfl
    · refine ⟨8,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e8]
      rfl
    · refine ⟨426,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e426]
      rfl
    · refine ⟨202,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e202]
      rfl
    · refine ⟨203,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e203]
      rfl
    · refine ⟨18,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e18]
      rfl
    · refine ⟨42,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e42]
      rfl
    · refine ⟨43,by decide,?_⟩
      rw [←project wr ink (fun _ => rfl),localWord _ _ _ e43]
      rfl
  · intro i lt
    have hi : i < 7 := by omega
    interval_cases i
    · refine ⟨39,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e39]
      rfl
    · refine ⟨40,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e40]
      rfl
    · refine ⟨41,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e41]
      rfl
    · refine ⟨146,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e146]
      rfl
    · refine ⟨144,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e144]
      rfl
    · refine ⟨145,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e145]
      rfl
    · refine ⟨42,by decide,?_⟩
      rw [←project mv right (fun _ => rfl),localWord _ _ _ e42]
      rfl
end QuickStream.Wire
#print axioms QuickStream.Wire.earlyRun
