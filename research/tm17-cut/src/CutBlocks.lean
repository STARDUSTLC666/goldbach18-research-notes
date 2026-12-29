import CutGreedy
/-! Each theorem proves that a bounded sequence exists through the
previous row, none reaches the given row, and the row has a representation. -/
set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 18000
namespace TM17.Cut.Jump

theorem block0 : FirstBlock 6 0 3 :=
  first (i:=2) (p:=5) (q:=7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block1 : FirstBlock 6 1 3 :=
  first (i:=2) (p:=5) (q:=7) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block2 : FirstBlock 6 2 46 :=
  first (i:=45) (p:=19) (q:=79) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block3 : FirstBlock 6 3 46 :=
  first (i:=45) (p:=19) (q:=79) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block4 : FirstBlock 6 4 151 :=
  first (i:=150) (p:=31) (q:=277) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block5 : FirstBlock 6 5 151 :=
  first (i:=150) (p:=31) (q:=277) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block6 : FirstBlock 6 6 275 :=
  first (i:=274) (p:=47) (q:=509) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block7 : FirstBlock 6 7 275 :=
  first (i:=274) (p:=47) (q:=509) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block8 : FirstBlock 6 8 275 :=
  first (i:=274) (p:=47) (q:=509) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block9 : FirstBlock 6 9 275 :=
  first (i:=274) (p:=47) (q:=509) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block10 : FirstBlock 6 10 478 :=
  first (i:=477) (p:=43) (q:=919) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block11 : FirstBlock 6 11 478 :=
  first (i:=477) (p:=43) (q:=919) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block12 : FirstBlock 6 12 913 :=
  first (i:=912) (p:=31) (q:=1801) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

theorem block13 : FirstBlock 6 13 913 :=
  first (i:=912) (p:=31) (q:=1801) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) (by decide +kernel) rfl

end TM17.Cut.Jump
#print axioms TM17.Cut.Jump.block0
#print axioms TM17.Cut.Jump.block1
#print axioms TM17.Cut.Jump.block2
#print axioms TM17.Cut.Jump.block3
#print axioms TM17.Cut.Jump.block4
#print axioms TM17.Cut.Jump.block5
#print axioms TM17.Cut.Jump.block6
#print axioms TM17.Cut.Jump.block7
#print axioms TM17.Cut.Jump.block8
#print axioms TM17.Cut.Jump.block9
#print axioms TM17.Cut.Jump.block10
#print axioms TM17.Cut.Jump.block11
#print axioms TM17.Cut.Jump.block12
#print axioms TM17.Cut.Jump.block13
