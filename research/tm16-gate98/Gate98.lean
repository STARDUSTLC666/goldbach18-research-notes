import Task16
/-! Eleven complete returns from state C reading zero to the next such
probe on canonical trial runs. The endpoints and time budgets are fixed;
the trajectory between them is free. -/
set_option autoImplicit false
set_option maxHeartbeats 16000000
set_option maxRecDepth 12000
namespace TM17.Gate98
open Bound16

def test (j : ℕ) : Tape 16 × Tape 16 × ℕ :=
  match j with
  | 0 => (⟨2,[true,true],false,[true,true]⟩,⟨2,[true,false,false,true],false,[true,true]⟩,10)
  | 1 => (⟨2,[true,false,false,true],false,[true,true]⟩,⟨2,[true,false,true],false,[true,true]⟩,10)
  | 2 => (⟨2,[true,false,true,false,false,true,true],false,[]⟩,⟨2,[false,false,false,true,true,false,true,true],false,[]⟩,11)
  | 3 => (⟨2,[true,true,true],false,[true]⟩,⟨2,[true,true,false,false,true],false,[true]⟩,12)
  | 4 => (⟨2,[true,false,true,false,true,true],false,[true,true]⟩,⟨2,[true,false,true,true,false,true],false,[true,true]⟩,12)
  | 5 => (⟨2,[true,true,true,true],false,[true,true]⟩,⟨2,[true,true,true,false,false,true],false,[true,true]⟩,14)
  | 6 => (⟨2,[false,false,false,true,true,false,true,true],false,[]⟩,⟨2,[true,true,false,true,true,true,false,true],false,[]⟩,18)
  | 7 => (⟨2,[true,true,false,false,true,true],false,[true,true]⟩,⟨2,[true,true,false,true,true],false,[true,true]⟩,22)
  | 8 => (⟨2,[true,true,true,false,false,true],false,[true,true]⟩,⟨2,[true,true,false,false,true,true],false,[true,true]⟩,24)
  | 9 => (⟨2,[true,true,false,false,true],false,[true]⟩,⟨2,[true,true],false,[true,true]⟩,39)
  | _ => (⟨2,[true,true,true,false,true,true,true,false,true,true,false,true,true,true,true],false,[]⟩,⟨2,[true,true],false,[true,true,true,true,true,true,true,true,true,true]⟩,97)

def selectors : ℕ → ℕ
  | 0 => 46316835694926478169428394003473022269768934926434638186828859360460677736038
  | 1 => 0
  | 2 => 10384593717220770984512821305278464
  | 3 => 0
  | 4 => 1688849860263936
  | 5 => 7719472615821078087966688074922251648255906636546768413760845151068040007953
  | 6 => 15438945231642159389809464667825054380435997955418741862482944901982460191266
  | 7 => 69475253542389717253921911647328056716358388827474693901233451971153439070617
  | 8 => 69475253542389717254142591005212744711961990800651990232828599420255280404889
  | 9 => 69475253542389717254142591005212744711950027747422274180818416141205354682777
  | 10 => 46373374800959897572475439096479186338898929300210331093829302611562981647974
  | 11 => 7719472615821090943470948236595254618437607810694709303815044604422211571985
  | 12 => 0
  | 13 => 0
  | 14 => 100433627766186892221372630771322662657637687111424552206336
  | 15 => 15438945231642159389809464667642366675769635090643281267838142490264759050786
  | 16 => 0
  | 17 => 7719472615821079694904732333912527190217998653190817277537112150704854733073
  | 18 => 69475253542389717254142591005212744711961990787975483021620485791277548935577
  | 19 => 69475253542389717254142591005212744711950027747422274180818416141205354682777
  | 20 => 14167099448608935641088
  | 21 => 15438945231642159389809464667825054380436034301496751464605350129367408321058
  | 22 => 7719472615821079694904732333912527190218580514957507522179319412600823943441
  | 23 => 7724683434312983703590370006121772358615031940788280643556688213705938243857
  | 24 => 7719472615821079694904732333912527190217915900959634373999415963049962574097
  | 25 => 46316835694926478169428394003440909196683050829110826752516245719892065936998
  | 26 => 23073609188353879850770287239682472565818462388403288142307667269506250781491
  | 27 => 0
  | 28 => 69475253542389717250611721279057736782304359248830026064616975467236858370457
  | 29 => 65404437905140319758782673563501060451495467900982912344162369716969681820057
  | 30 => 69475253542389717254142591005212744711961990799384338423674550404816596670873
  | _ => 69475253542389717254142591005212744711961990799384338423674509872351231447193

def missCodes : ℕ := 23640850917814958548370785544728994404257591980248886720962967067943449774015825236288001913247729094455264386482182

def slot (s : Fin 16) (b : Bool) : Fin 32 :=
  ⟨2*s.val + if b then 1 else 0, by split <;> omega⟩

def decode (a : Fin 64) : Move 16 :=
  (decide (32 ≤ a.val), decide (16 ≤ a.val%32), ⟨a.val%16,by omega⟩)

def edit (d : Fin 32) (u : Option (Move 16)) : Machine 16 := fun s =>
  (if slot s false = d then u else (quotient16 s).1,
   if slot s true = d then u else (quotient16 s).2)

def patched (d : Fin 32) (a : Fin 64) := edit d (some (decode a))

def special (g : Fin 3) : Machine 16 :=
  match g.val with
  | 0 => quotient16
  | 1 => patched 24 29
  | _ => patched 31 13

def without (m : Machine 16) (d : Fin 32) : Machine 16 := fun s =>
  (if slot s false = d then none else (m s).1,
   if slot s true = d then none else (m s).2)

def observed (y x : Tape 16) : Bool :=
  (x.s == y.s) && (x.here == y.here) &&
    (List.range 28).all (fun j => (view x).2 ((j:ℤ)-15) == (view y).2 ((j:ℤ)-15))

def scan (m : Machine 16) (y : Tape 16) : ℕ → Tape 16 → Bool
  | 0,x => observed y x
  | n+1,x => observed y x ||
    match finiteStep m x with
    | none => false
    | some z => scan m y n z

def pass (m : Machine 16) (j : ℕ) :=
  let p := test j
  scan m p.2.1 p.2.2 p.1

def exception (d : Fin 32) (a : Fin 64) :=
  decide ((d=24 ∧ a=29) ∨ (d=31 ∧ a=13) ∨
    act quotient16 ⟨d.val/2,by omega⟩ (d.val%2 == 1) = some (decode a))

def check (d : Fin 32) (a : Fin 64) :=
  exception d a || !pass (patched d a) ((selectors d.val >>> (4*a.val))%16)

theorem noHole : ∀ g : Fin 3, ∀ d : Fin 32,
    pass (without (special g) d) ((missCodes >>> (4*(32*g.val+d.val)))%16) = false :=
  by decide +kernel

theorem anchor : ∀ i : Fin 11, pass quotient16 i.val = true := by decide +kernel

end TM17.Gate98
#print axioms TM17.Gate98.noHole
