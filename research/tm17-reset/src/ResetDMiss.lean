import ResetDOrbit
/-! # Arbitrarily long waiting cannot repair the missed decrement
The actual blank run visits (4,2) after 87 moves and lives forever.
Its prescribed successor (3,3) would halt after a further 545 moves.
-/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.ResetD
variable (o : Slots)

def end33 : Tape 17 :=
  ⟨4,true::false::one 7 (zero 3 []),true,[false,true,true,false]⟩

set_option maxRecDepth 12000 in
theorem stop33Z : Go (table o) 545 (pairZ 3 3 [] (zero 4 [])) end33 := by rfl

theorem stop33 : run (table o) (pair 3 3) 545=some (view end33) ∧
    step (table o) (view end33)=none := by
  have h := iterate_sound (stop33Z o)
  rw [viewPair (by decide : 1≤3) (by decide : 1≤3) allZero_nil
    (allZero_zero 4 allZero_nil)] at h
  exact ⟨h,rfl⟩

private theorem cutoff {M : Machine 17} {x y : Config 17} {t : ℕ}
    (path : run M x t=some y) (stop : step M y=none) (u : ℕ) (lt : t<u) :
    run M x u=none := by
  rw [show u=t+(1+(u-t-1)) by omega,run_add,path,Option.bind_some,run_add]
  change (step M y).bind _=none
  rw [stop];rfl

theorem firstMiss : ¬reaches (table o) (pair 4 2) (pair 3 3) := by
  rintro ⟨t,_,g⟩
  obtain ⟨z,h⟩ := pairForever o (t+546)
  rw [run_add,g,Option.bind_some,cutoff (stop33 o).1 (stop33 o).2 546 (by decide)] at h
  contradiction

theorem blankMiss (t : ℕ) : run (table o) (blank 3) t ≠ some (pair 3 3) := by
  intro g
  obtain ⟨z,h⟩ := forever o (t+546)
  rw [run_add,g,Option.bind_some,cutoff (stop33 o).1 (stop33 o).2 546 (by decide)] at h
  contradiction

/-- A second obstruction: if x stops at time t, it cannot first visit a
configuration still running at time t measured from that configuration. -/
private theorem tooLate {M : Machine 17} {x y u v : Config 17} {t : ℕ}
    (px : run M x t=some u) (hx : step M u=none) (py : run M y t=some v) :
    ¬reaches M x y := by
  rintro ⟨j,gt,path⟩
  have impossible := cutoff px hx (j+t) (by omega)
  rw [run_add,path,Option.bind_some,py] at impossible
  contradiction

private theorem differentStops {M : Machine 17} {x y u v : Config 17} {t s : ℕ}
    (px : run M x t=some u) (hx : step M u=none)
    (py : run M y s=some v) (hy : step M v=none) (ne : u≠v) :
    ¬reaches M x y := by
  rintro ⟨j,_,path⟩
  have e : run M x (j+s)=some v := by rw [run_add,path,Option.bind_some,py]
  rcases lt_trichotomy t (j+s) with lt|eq|gt
  · rw [cutoff px hx _ lt] at e; contradiction
  · rw [←eq,px] at e; exact ne (Option.some.inj e)
  · rw [cutoff e hy _ gt] at px; contradiction

set_option maxRecDepth 45000

def tape6_4 : Tape 17 := ⟨4,[true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false],true,[false,true,true,false]⟩

theorem path6_4 : run (table o) (pair 6 4) 1579=some (view tape6_4) := by
  have g : Go (table o) 1579 (pairZ 6 4 (zero 0 []) (zero 7 [])) tape6_4 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤6) (by decide : 1≤4) (allZero_zero 0 allZero_nil)
    (allZero_zero 7 allZero_nil)] at h

def tape3_9 : Tape 17 := ⟨4,[true,false,true,true,true,true,true,true,true,false,true,true,true,true,true,true,false,false,false],true,[false,true,true,false]⟩

theorem path3_9 : run (table o) (pair 3 9) 1474=some (view tape3_9) := by
  have g : Go (table o) 1474 (pairZ 3 9 (zero 0 []) (zero 5 [])) tape3_9 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤3) (by decide : 1≤9) (allZero_zero 0 allZero_nil)
    (allZero_zero 5 allZero_nil)] at h

def tape5_5 : Tape 17 := ⟨5,[true,false,true,true,true,true,false,true,true,true,true,true,true,false,false,false],true,[false,false,true,false,true,true,false]⟩

theorem path5_5 : run (table o) (pair 5 5) 1579=some (view tape5_5) := by
  have g : Go (table o) 1579 (pairZ 5 5 (zero 0 []) (zero 7 [])) tape5_5 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤5) (by decide : 1≤5) (allZero_zero 0 allZero_nil)
    (allZero_zero 7 allZero_nil)] at h

def tape4_6 : Tape 17 := ⟨4,[true,false,true,true,true,true,true,true,true,false,true,false,true,true,true,false,false,false],true,[false,true,true,false]⟩

theorem path4_6 : run (table o) (pair 4 6) 706=some (view tape4_6) := by
  have g : Go (table o) 706 (pairZ 4 6 (zero 0 []) (zero 6 [])) tape4_6 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤4) (by decide : 1≤6) (allZero_zero 0 allZero_nil)
    (allZero_zero 6 allZero_nil)] at h

def tape2_10 : Tape 17 := ⟨7,[true,false,false,false],false,[true,true,false,true,true,true,true,false,true,true,true,false,true,true,false,true,true,false,true,true,false]⟩

theorem path2_10 : run (table o) (pair 2 10) 1474=some (view tape2_10) := by
  have g : Go (table o) 1474 (pairZ 2 10 (zero 0 []) (zero 7 [])) tape2_10 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤2) (by decide : 1≤10) (allZero_zero 0 allZero_nil)
    (allZero_zero 7 allZero_nil)] at h

def tape1_11 : Tape 17 := ⟨4,[true,false,false,false],true,[false,true,true,true,true,true,true,true,true,true,true,true,false,false]⟩

theorem path1_11 : run (table o) (pair 1 11) 1=some (view tape1_11) := by
  have g : Go (table o) 1 (pairZ 1 11 (zero 0 []) (zero 0 [])) tape1_11 := by rfl
  have h := iterate_sound g
  rwa [viewPair (by decide : 1≤1) (by decide : 1≤11) (allZero_zero 0 allZero_nil)
    (allZero_zero 0 allZero_nil)] at h

theorem leftMiss :
    run (table o) (pair 6 4) 1579=some (view tape6_4) ∧ step (table o) (view tape6_4)=none ∧
    ¬reaches (table o) (pair 6 4) (pair 5 5) ∧ ¬reaches (table o) (pair 6 4) (pair 4 6) := by
  refine ⟨path6_4 o,rfl,tooLate (path6_4 o) rfl (path5_5 o),
    differentStops (path6_4 o) rfl (path4_6 o) rfl ?_⟩
  intro eq
  have bad : (view tape6_4).2 (-12)≠(view tape4_6).2 (-12) := by decide +kernel
  exact bad (congrArg (fun x : Config 17 => x.2 (-12)) eq)

theorem rightMiss :
    run (table o) (pair 3 9) 1474=some (view tape3_9) ∧ step (table o) (view tape3_9)=none ∧
    ¬reaches (table o) (pair 3 9) (pair 2 10) ∧ ¬reaches (table o) (pair 3 9) (pair 1 11) := by
  refine ⟨path3_9 o,rfl,tooLate (path3_9 o) rfl (path2_10 o),
    differentStops (path3_9 o) rfl (path1_11 o) rfl ?_⟩
  intro eq
  have bad : (view tape3_9).2 (-12)≠(view tape1_11).2 (-12) := by decide +kernel
  exact bad (congrArg (fun x : Config 17 => x.2 (-12)) eq)

end TM17.ResetD
#print axioms TM17.ResetD.stop33
#print axioms TM17.ResetD.firstMiss
#print axioms TM17.ResetD.blankMiss
#print axioms TM17.ResetD.leftMiss
#print axioms TM17.ResetD.rightMiss
