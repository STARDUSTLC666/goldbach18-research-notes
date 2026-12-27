import CoreSpeed
/-! A sharp uniform merger, an exact two-step unit rule and a 16-step boot.
P is renumbered to 0 for the boot. J0 is arbitrary throughout. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000
namespace SesameDown.Speed

def fast (j : Slot) : Controller where
  e := some (false,false,15)
  j := j
  o := some (true,false,15)
  p0 := some (true,false,16)
  p1 := some (true,false,15)
  q0 := some (true,false,17)
  q1 := some (true,false,4)
  r0 := some (true,false,3)
  r1 := some (true,false,17)

variable (j : Slot)
abbrev original := (fast j).table

theorem fast_run {p q : ℕ} (hq : 2 ≤ q) :
    run (original j) (gate 3 p q) (p+q+7) = some (pair 14 (p+q) 2) := by
  obtain ⟨r,rfl⟩ : ∃ r, q=r+2 := ⟨q-2,by omega⟩
  let tail := [false,true,true,true]
  have a : Go (original j) 5
      (R 3 (one (r+2) (false::false::one p [false])) [false])
      (L 15 (one r (false::false::one p [false])) tail) := by rfl
  have sp : act (original j) 15 true = some (true,false,15) := rfl
  have sr : act (original j) 17 true = some (true,false,17) := rfl
  have b := Go.sweepL sp r (false::false::one p [false]) tail
  have c : Go (original j) 2 (L 15 (false::false::one p [false]) (one r tail))
      (L 17 (one p [false]) (one (r+2) tail)) := by rfl
  have d := Go.sweepL sr p [false] (one (r+2) tail)
  have e : Go (original j) 2 (L 17 [false] (one p (one (r+2) tail)))
      (pairTape 14 (p+(r+2)) 2 [false] []) := by
    unfold one
    rw [rep_add]
    rfl
  have z := (((a.plus b).plus c).plus d).plus e
  rw [←gate_view,←view_pairTape (e:=14) (p:=p+(r+2)) (q:=2)
      (allZero_cons allZero_nil) allZero_nil]
  exact iterate_sound (z.time (by omega))

theorem sharp (p q : ℕ) (hp : 5 ≤ p) (hq : 2 ≤ q) :
    IsLeast {t : ℕ | ∃ c : Controller,
      run c.table (gate 3 p q) t = some (pair 14 (p+q) 2)} (p+q+7) := by
  refine ⟨⟨fast none,fast_run none hq⟩,?_⟩
  rintro t ⟨c,path⟩
  exact core_floor c hp hq path

theorem to_gate (c : Controller) {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches c.table (pair 14 p q) (gate 3 p q) := by
  have a := c.core.prime p hp [] (one (q+1) [false])
  have b := Go.stepR (wire c) (one p [false]) (one (q+1) [false])
  have d := c.core.prime q hq (false::one p [false]) []
  rw [←view_pairTape (e:=14) (p:=p) (q:=q) allZero_nil (allZero_cons allZero_nil),←gate_view]
  exact ((a.trans_run (Run.ofGo b)).trans_run d.run).reaches

theorem unit_rule (c : Controller) (q : ℕ) :
    run c.table (pair 14 1 q) 2 = some (output 2 (q+1)) := by
  have u : Go c.table 2 (pairTape 14 1 q [] [])
      (R 2 [true,false] (false :: one (q+1) [])) := by rfl
  rw [←view_pairTape (e:=14) (p:=1) (q:=q) allZero_nil allZero_nil, iterate_sound u]
  apply congrArg some
  apply Prod.ext
  · rfl
  funext i
  apply Bool.eq_iff_iff.mpr
  simp only [output,decide_eq_true_eq]
  cases i with
  | negSucc m =>
    cases m with
    | zero => exact iff_of_true rfl (by omega)
    | succ m =>
      have h : (view (R (2 : Fin 18) [true,false] (false :: one (q+1) []))).2
          (.negSucc (m+1)) = false := allZero_cons allZero_nil m
      rw [h]
      exact iff_of_false (by decide) (by omega)
  | ofNat m =>
    cases m with
    | zero =>
      change false = true ↔ ((0:ℤ) = -1 ∨ 1 ≤ 0 ∧ 0 ≤ ((q+1:ℕ):ℤ))
      simp
    | succ m =>
      change (rep true (q+1) [])[m]?.getD false = true ↔ _
      simp [read_rep]
      omega

/-- Renumber P to 0 by interchanging A and P. -/
def swap : Equiv.Perm (Fin 18) := Equiv.swap 0 15

def rename (x : Config 18) : Config 18 := (swap x.1,x.2)
def relabel (M : Machine 18) : Machine 18 :=
  fun i =>
    let row := M (swap.symm i)
    let up := fun m : Move 18 => (m.1,m.2.1,swap m.2.2)
    (row.1.map up,row.2.map up)

theorem step_rename (M : Machine 18) (x : Config 18) :
    step (relabel M) (rename x) = (step M x).map rename := by
  cases h : x.2 0 <;> simp [step,relabel,rename,h,Function.comp_def]

theorem run_rename (M : Machine 18) (x : Config 18) (t : ℕ) :
    run (relabel M) (rename x) t = (run M x t).map rename := by
  induction t with
  | zero => rfl
  | succ t ih =>
    change (run _ _ t).bind _ = ((run _ _ t).bind _).map _
    rw [ih]
    cases run M x t with
    | none => rfl
    | some y => exact step_rename M y

def machine := relabel (original j)
def blank : Config 18 := (0,fun _ => false)

theorem boot : run (machine j) blank 16 = some (pair 14 2 2) := by
  have e : view (R (15 : Fin 18) [] []) = (15,fun _ => false) := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc n => exact allZero_nil n
    | ofNat n =>
      cases n with
      | zero => rfl
      | succ n => exact allZero_nil n
  have g : Go (original j) 16 (R 15 [] []) (pairTape 14 2 2 [false] []) := by rfl
  have z := iterate_sound g
  rw [e,view_pairTape (allZero_cons allZero_nil) allZero_nil] at z
  change run (relabel (original j)) (rename (15,fun _ => false)) _ = _
  rw [run_rename,z]
  rfl

theorem unit (q : ℕ) : run (machine j) (pair 14 1 q) 2 = some (output 2 (q+1)) := by
  change run (relabel (original j)) (rename (pair 14 1 q)) _ = _
  rw [run_rename, unit_rule]
  rfl

theorem halted (n : ℕ) : step (machine j) (output 2 n) = none :=
  output_halt (M:=machine j) rfl n

theorem merge {p q : ℕ} (hq : 2 ≤ q) :
    run (machine j) (gate 3 p q) (p+q+7) = some (pair 14 (p+q) 2) := by
  change run (relabel (original j)) (rename (gate 3 p q)) _ = _
  rw [run_rename,fast_run j hq]
  rfl

theorem primes {p q : ℕ} (hp : p.Prime) (hq : q.Prime) :
    reaches (machine j) (pair 14 p q) (pair 14 (p+q) 2) := by
  obtain ⟨t,ht,path⟩ := to_gate (fast j) hp hq
  have x : reaches (machine j) (pair 14 p q) (gate 3 p q) := by
    refine ⟨t,ht,?_⟩
    change run (relabel (original j)) (rename (pair 14 p q)) _ = _
    rw [run_rename,path]
    rfl
  exact x.trans ⟨_,by omega,merge j hq.two_le⟩

end SesameDown.Speed
#print axioms SesameDown.Speed.sharp
#print axioms SesameDown.Speed.boot
#print axioms SesameDown.Speed.unit
#print axioms SesameDown.Speed.halted
#print axioms SesameDown.Speed.merge
#print axioms SesameDown.Speed.primes
