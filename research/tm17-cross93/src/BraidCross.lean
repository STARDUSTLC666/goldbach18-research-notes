import BraidSwitch
/-! Eighteen successive candidates from a single blank trajectory,
four of which are rejected by the right trial. -/
set_option autoImplicit false
set_option maxHeartbeats 15000000
set_option maxRecDepth 12000
namespace TM17.Braid.Switch
local notation "M" => table alt

def c363134 := pair 29 15 [] []
theorem e363134 (w : Wiring) : Go (table w) 5511 c357623 c363134 :=
  (badLeft w (p:=30) (by decide) (by decide) 14 [] []).time (by decide +kernel)
theorem p363134 : run M (blank 0) 363134=some (view c363134) :=
  extendPath p357623 (e363134 alt) (by decide)

def c380089 := pair 28 16 [] []
theorem e380089 (w : Wiring) : Go (table w) 16955 c363134 c380089 :=
  (badRight w (p:=29) (q:=15) (by decide) (by decide) (by decide) [] []).time (by decide +kernel)
theorem p380089 : run M (blank 0) 380089=some (view c380089) :=
  extendPath p363134 (e380089 alt) (by decide)

def c384636 := pair 27 17 [] []
theorem e384636 (w : Wiring) : Go (table w) 4547 c380089 c384636 :=
  (badLeft w (p:=28) (by decide) (by decide) 16 [] []).time (by decide +kernel)
theorem p384636 : run M (blank 0) 384636=some (view c384636) :=
  extendPath p380089 (e384636 alt) (by decide)

def c391263 := pair 26 18 [] []
theorem e391263 (w : Wiring) : Go (table w) 6627 c384636 c391263 :=
  (badLeft w (p:=27) (by decide) (by decide) 17 [] []).time (by decide +kernel)
theorem p391263 : run M (blank 0) 391263=some (view c391263) :=
  extendPath p384636 (e391263 alt) (by decide)

def c394966 := pair 25 19 [] []
theorem e394966 (w : Wiring) : Go (table w) 3703 c391263 c394966 :=
  (badLeft w (p:=26) (by decide) (by decide) 18 [] []).time (by decide +kernel)
theorem p394966 : run M (blank 0) 394966=some (view c394966) :=
  extendPath p391263 (e394966 alt) (by decide)

def c402313 := pair 24 20 [] []
theorem e402313 (w : Wiring) : Go (table w) 7347 c394966 c402313 :=
  (badLeft w (p:=25) (by decide) (by decide) 19 [] []).time (by decide +kernel)
theorem p402313 : run M (blank 0) 402313=some (view c402313) :=
  extendPath p394966 (e402313 alt) (by decide)

def c405284 := pair 23 21 [] []
theorem e405284 (w : Wiring) : Go (table w) 2971 c402313 c405284 :=
  (badLeft w (p:=24) (by decide) (by decide) 20 [] []).time (by decide +kernel)
theorem p405284 : run M (blank 0) 405284=some (view c405284) :=
  extendPath p402313 (e405284 alt) (by decide)

def c416689 := pair 22 22 [] []
theorem e416689 (w : Wiring) : Go (table w) 11405 c405284 c416689 :=
  (badRight w (p:=23) (q:=21) (by decide) (by decide) (by decide) [] []).time (by decide +kernel)
theorem p416689 : run M (blank 0) 416689=some (view c416689) :=
  extendPath p405284 (e416689 alt) (by decide)

def c419032 := pair 21 23 [] []
theorem e419032 (w : Wiring) : Go (table w) 2343 c416689 c419032 :=
  (badLeft w (p:=22) (by decide) (by decide) 22 [] []).time (by decide +kernel)
theorem p419032 : run M (blank 0) 419032=some (view c419032) :=
  extendPath p416689 (e419032 alt) (by decide)

def c422355 := pair 20 24 [] []
theorem e422355 (w : Wiring) : Go (table w) 3323 c419032 c422355 :=
  (badLeft w (p:=21) (by decide) (by decide) 23 [] []).time (by decide +kernel)
theorem p422355 : run M (blank 0) 422355=some (view c422355) :=
  extendPath p419032 (e422355 alt) (by decide)

def c424166 := pair 19 25 [] []
theorem e424166 (w : Wiring) : Go (table w) 1811 c422355 c424166 :=
  (badLeft w (p:=20) (by decide) (by decide) 24 [] []).time (by decide +kernel)
theorem p424166 : run M (blank 0) 424166=some (view c424166) :=
  extendPath p422355 (e424166 alt) (by decide)

def c436243 := pair 18 26 [] []
theorem e436243 (w : Wiring) : Go (table w) 12077 c424166 c436243 :=
  (badRight w (p:=19) (q:=25) (by decide) (by decide) (by decide) [] []).time (by decide +kernel)
theorem p436243 : run M (blank 0) 436243=some (view c436243) :=
  extendPath p424166 (e436243 alt) (by decide)

def c437610 := pair 17 27 [] []
theorem e437610 (w : Wiring) : Go (table w) 1367 c436243 c437610 :=
  (badLeft w (p:=18) (by decide) (by decide) 26 [] []).time (by decide +kernel)
theorem p437610 : run M (blank 0) 437610=some (view c437610) :=
  extendPath p436243 (e437610 alt) (by decide)

def c447711 := pair 16 28 [] []
theorem e447711 (w : Wiring) : Go (table w) 10101 c437610 c447711 :=
  (badRight w (p:=17) (q:=27) (by decide) (by decide) (by decide) [] []).time (by decide +kernel)
theorem p447711 : run M (blank 0) 447711=some (view c447711) :=
  extendPath p437610 (e447711 alt) (by decide)

def c448714 := pair 15 29 [] []
theorem e448714 (w : Wiring) : Go (table w) 1003 c447711 c448714 :=
  (badLeft w (p:=16) (by decide) (by decide) 28 [] []).time (by decide +kernel)
theorem p448714 : run M (blank 0) 448714=some (view c448714) :=
  extendPath p447711 (e448714 alt) (by decide)

def c450071 := pair 14 30 [] []
theorem e450071 (w : Wiring) : Go (table w) 1357 c448714 c450071 :=
  (badLeft w (p:=15) (by decide) (by decide) 29 [] []).time (by decide +kernel)
theorem p450071 : run M (blank 0) 450071=some (view c450071) :=
  extendPath p448714 (e450071 alt) (by decide)

def c450782 := pair 13 31 [] []
theorem e450782 (w : Wiring) : Go (table w) 711 c450071 c450782 :=
  (badLeft w (p:=14) (by decide) (by decide) 30 [] []).time (by decide +kernel)
theorem p450782 : run M (blank 0) 450782=some (view c450782) :=
  extendPath p450071 (e450782 alt) (by decide)

def c471293 := tag 13 31 [] []
theorem e471293 (w : Wiring) : Go (table w) 20511 c450782 c471293 :=
  (planted w (p:=13) (q:=31) (by decide) (by decide) [] []).time (by decide +kernel)
theorem p471293 : run M (blank 0) 471293=some (view c471293) :=
  extendPath p450782 (e471293 alt) (by decide)

end TM17.Braid.Switch
#print axioms TM17.Braid.Switch.p380089
#print axioms TM17.Braid.Switch.p471293
