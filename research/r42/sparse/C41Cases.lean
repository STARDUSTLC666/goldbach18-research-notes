import C41Filter
namespace Goldbach18F12.Clean34.Low41
open Ctrl38 Room39 Cell Blank40
theorem assemble {o x : Cell} {f : Chart → Bool}
    (b0 : block o x f [skip] = true)
    (b1 : block o x f [(hit false false .P)] = true)
    (b2 : block o x f [(hit false true .P)] = true)
    (b3 : block o x f [(hit true true .P)] = true)
    (b4 : block o x f [(hit false false .X)] = true)
    (b5 : block o x f [(hit false true .X)] = true)
    (b6 : block o x f [(hit true false .X)] = true)
    (b7 : block o x f [(hit true true .X)] = true)
    (b8 : block o x f [(hit false false .Y)] = true)
    (b9 : block o x f [(hit true false .Y)] = true)
    (b10 : block o x f [(hit false false .Z)] = true)
    (b11 : block o x f [(hit true false .Z)] = true)
    : block o x f pList = true := by
  apply List.all_eq_true.mpr
  intro p hp
  simp [pList,commonP,moves] at hp
  rcases hp with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact List.all_eq_true.mp b0 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b1 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b2 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b3 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b4 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b5 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b6 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b7 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b8 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b9 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b10 _ (List.mem_singleton_self _)
  · exact List.all_eq_true.mp b11 _ (List.mem_singleton_self _)

def omitRX (_ : Chart) : Bool :=
  false

def omitLX (_ : Chart) : Bool :=
  false

def omitRP (_ : Chart) : Bool :=
  false

def omitLP (g : Chart) : Bool :=
  (g.p == (hit false true .P))

def omitLA (g : Chart) : Bool :=
  (g.p == (hit true false .Y) && g.u == (hit true false .O) && g.v == (hit true false .Z) && g.w == (hit false false .X)) ||
  (g.p == (hit true false .Y) && g.v == (hit true false .Z) && g.w == (hit true false .O))

def omitLK (g : Chart) : Bool :=
  (g.p == (hit false true .P)) ||
  (g.p == (hit true false .X) && g.u == (hit true false .Z)) ||
  (g.p == (hit true true .X)) ||
  (g.p == (hit true false .Y) && g.v == (hit true false .Z))

def omitRY (_ : Chart) : Bool :=
  false

def omitLY (g : Chart) : Bool :=
  (g.v == (hit true true .Z) && g.w == (hit false true .O)) ||
  (g.p == (hit false true .P) && g.v == (hit true true .Z) && g.w == (hit false false .P)) ||
  (g.v == (hit true true .Z) && g.w == (hit false true .P)) ||
  (g.p == (hit false true .P) && g.v == (hit true true .Z) && g.w == (hit true false .P)) ||
  (g.p == (hit false true .P) && g.v == (hit false true .P)) ||
  (g.u == (hit true true .Z) && g.v == (hit true false .O) && g.w == (hit true false .Z)) ||
  (g.u == (hit false true .P) && g.v == (hit false true .X))

def omitRZ (g : Chart) : Bool :=
  (g.v == (hit false true .P) && g.w == (hit false false .Y)) ||
  (g.v == (hit true false .P) && g.w == (hit true false .Y)) ||
  (g.v == (hit true false .O) && g.w == (hit true false .Y)) ||
  (g.v == (hit false true .O) && g.w == (hit false false .Y)) ||
  (g.v == (hit false false .P) && g.w == (hit false false .Y)) ||
  (g.p == (hit false true .P) && g.v == (hit false true .P) && g.w == (hit true false .Y)) ||
  (g.w == (hit false true .O)) ||
  (g.p == (hit false true .P) && g.w == (hit false false .P)) ||
  (g.w == (hit false true .P)) ||
  (g.p == (hit false true .P) && g.w == (hit true false .P)) ||
  (g.v == (hit false false .X) && g.w == (hit true false .Y)) ||
  (g.p == (hit true false .Y) && g.u == (hit true false .O) && g.v == (hit false false .X))

def omitLZ (g : Chart) : Bool :=
  (g.v == (hit false true .O) && g.w == (hit false true .Y)) ||
  (g.v == (hit false true .P) && g.w == (hit false true .Y)) ||
  (g.v == (hit false true .O) && g.w == (hit true true .Y)) ||
  (g.v == (hit false false .P) && g.w == (hit false true .Y)) ||
  (g.p == (hit false true .P) && g.v == (hit false false .P) && g.w == (hit true true .Y)) ||
  (g.v == (hit false true .P) && g.w == (hit true true .Y)) ||
  (g.p == (hit false true .P) && g.v == (hit true false .P) && g.w == (hit true true .Y)) ||
  (g.u == (hit true false .X) && g.v == (hit true false .O) && g.w == (hit false true .Y)) ||
  (g.p == (hit false true .P) && g.w == (hit false true .P)) ||
  (g.u == (hit true false .Y) && g.v == (hit true false .X) && g.w == (hit false false .P))

end Goldbach18F12.Clean34.Low41
#print axioms Goldbach18F12.Clean34.Low41.assemble
