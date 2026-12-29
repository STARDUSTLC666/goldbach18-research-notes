import TurnBranch
/-! A direct jump Q0 -> D turns the empty-tape initialization over to Q.
All 69 choices of E0 have exactly the same run. This holds for every
intermediate configuration, independent of the trial lemmas. -/
set_option autoImplicit false
set_option maxHeartbeats 9000000
set_option maxRecDepth 10000
namespace TM17.Turn.Branch
namespace Direct
variable (e : Hole) {p q : ℕ}

theorem join (p : ℕ) (hq : 2≤q) (l r : Bits) :
    Go (direct e) (q+5) (accepted p q l r)
      (gate (p+q) (q-1) (false::l) (one 3 (false::r))) := by
  obtain ⟨k,rfl⟩ : ∃ k,q=k+2 := ⟨q-2,by omega⟩
  let x := false::back p l
  let y := false::one 3 (false::r)
  have g : Go (direct e) 5 (accepted p (k+2) l r) (L 16 (one (k+1) x) y) := rfl
  have scan := Go.sweepL (show act (direct e) 16 true=some (true,false,16) from rfl)
    (k+1) x y
  have post : Go (direct e) 1 (L 16 x (one (k+1) y))
      (gate (p+(k+2)) (k+1) (false::l) (one 3 (false::r))) := by
    unfold gate
    rw [show p+(k+2)-(k+1)=p+1 by omega]
    rfl
  exact ((g.plus scan).plus post).time (by omega)

def cost (p q : ℕ) := both p q+(q+5)+turnCost (p+q) (q-1)

theorem lift (hp : p.Prime) (hq : q.Prime) (l r : Bits) :
    Go (direct e) (cost p q) (point p q l (false::false::r)) (point (p+q-1) 3 l r) := by
  have hp2 := hp.two_le
  have hq2 := hq.two_le
  exact ((twoPrimes false e hp hq l r).plus (join e p hq2 l r)).plus
    (turn false e _ _ (by omega) (by omega) (by omega) _ _)

def safe (x : Config 17) :=
  (x.1=2 → x.2 (-1)=true) ∧ (x.1=4 → x.2 0=true)

def rule (s : Fin 17) (b : Bool) :=
  let a := act (direct none) s b
  let v := a.getD (false,false,0)
  (s=4 → b=true) → a=some v ∧
    (v.2.2=2 → v.1=true ∧ v.2.1=true) ∧ (v.2.2=4 → s=2 ∧ v.2.1=false)

instance (s : Fin 17) (b : Bool) : Decidable (rule s b) := by unfold rule; infer_instance

theorem rows : ∀ s b, rule s b := by decide +kernel

theorem agree (s : Fin 17) (b : Bool) (h : s=4 → b=true) :
    act (direct e) s b=act (direct none) s b := by
  by_cases hs : s=4
  · rw [h hs,hs];rfl
  have w : s.val≠4 := by intro z; apply hs;exact Fin.ext z
  have h : direct e s=direct none s := by
    unfold direct machine
    split <;> first | rfl | omega
  unfold act
  rw [h]

theorem stepSafe {x : Config 17} (h : safe x) :
    ∃ z, safe z ∧ ∀ e, step (direct e) x=some z := by
  let v := (act (direct none) x.1 (x.2 0)).getD (false,false,0)
  obtain ⟨valid,c,k⟩ := rows x.1 (x.2 0) h.2
  refine ⟨result x v,⟨?_,?_⟩,?_⟩
  · intro eq
    obtain ⟨write,dir⟩ := c eq
    change v.1=true at write
    change v.2.1=true at dir
    change patch x v.1 (-1+displacement v.2.1)=true
    rw [dir,write];rfl
  · intro eq
    obtain ⟨src,dir⟩ := k eq
    change v.2.1=false at dir
    change patch x v.1 (0+displacement v.2.1)=true
    rw [dir]
    exact h.1 src
  · intro u
    rw [readStep,agree u _ _ h.2,valid];rfl

theorem safeRun (t : ℕ) : ∃ z, safe z ∧ ∀ e, run (direct e) (blank 16) t=some z := by
  induction t with
  | zero => exact ⟨blank 16,⟨by decide,by decide⟩,fun _ => rfl⟩
  | succ i ih =>
    obtain ⟨x,s,h⟩ := ih
    obtain ⟨y,u,g⟩ := stepSafe s
    refine ⟨y,u,fun e => ?_⟩
    rw [run_add,h,Option.bind_some]
    exact g e

theorem neverE0 (t : ℕ) {x : Config 17} (h : run (direct e) (blank 16) t=some x) :
    (x.1=4 → x.2 0=true) ∧ step (direct e) x≠none := by
  obtain ⟨z,s,g⟩ := safeRun t
  rw [g,Option.some.injEq] at h
  subst x
  obtain ⟨y,_,hy⟩ := stepSafe s
  exact ⟨s.2,by rw [hy];intro h;contradiction⟩

def padded (l r : Bits) : Tape 17 := ⟨16,zero 4 l,false,zero 7 r⟩

theorem load (l r : Bits) : Go (direct e) 166 (padded l r) (point 3 3 l r) := by
  have s0 : Go (direct e) 10 (padded l r)
      (R 1 (true::true::false::false::false::false::l) (true::false::false::false::false::false::r)) := rfl
  have s1 : Go (direct e) 10 (R 1 (true::true::false::false::false::false::l) (true::false::false::false::false::false::r))
      (R 14 (false::true::true::true::false::false::false::false::l) (false::false::false::false::r)) := rfl
  have s2 : Go (direct e) 10 (R 14 (false::true::true::true::false::false::false::false::l) (false::false::false::false::r))
      (R 15 (false::false::l) (false::true::false::true::true::true::true::false::false::false::r)) := rfl
  have s3 : Go (direct e) 10 (R 15 (false::false::l) (false::true::false::true::true::true::true::false::false::false::r))
      (R 12 (false::false::true::false::true::false::false::false::l) (false::false::false::false::r)) := rfl
  have s4 : Go (direct e) 10 (R 12 (false::false::true::false::true::false::false::false::l) (false::false::false::false::r))
      (R 10 (true::true::true::false::false::false::l) (false::false::true::false::false::false::r)) := rfl
  have s5 : Go (direct e) 10 (R 10 (true::true::true::false::false::false::l) (false::false::true::false::false::false::r))
      (R 11 (false::true::true::false::false::false::l) (true::false::true::false::false::false::r)) := rfl
  have s6 : Go (direct e) 10 (R 11 (false::true::true::false::false::false::l) (true::false::true::false::false::false::r))
      (R 11 (false::false::true::false::false::false::l) (true::true::true::false::false::false::r)) := rfl
  have s7 : Go (direct e) 10 (R 11 (false::false::true::false::false::false::l) (true::true::true::false::false::false::r))
      (R 7 (true::false::false::false::l) (false::false::true::false::true::false::false::false::r)) := rfl
  have s8 : Go (direct e) 10 (R 7 (true::false::false::false::l) (false::false::true::false::true::false::false::false::r))
      (R 12 (true::true::true::true::true::false::false::false::l) (false::false::false::false::r)) := rfl
  have s9 : Go (direct e) 10 (R 12 (true::true::true::true::true::false::false::false::l) (false::false::false::false::r))
      (R 12 (true::false::true::true::true::false::false::false::l) (false::false::false::false::r)) := rfl
  have s10 : Go (direct e) 10 (R 12 (true::false::true::true::true::false::false::false::l) (false::false::false::false::r))
      (R 1 (true::false::false::true::true::false::false::false::l) (true::false::false::false::r)) := rfl
  have s11 : Go (direct e) 10 (R 1 (true::false::false::true::true::false::false::false::l) (true::false::false::false::r))
      (R 11 (false::false::true::false::false::false::l) (false::true::true::false::false::false::r)) := rfl
  have s12 : Go (direct e) 10 (R 11 (false::false::true::false::false::false::l) (false::true::true::false::false::false::r))
      (R 7 (true::false::false::false::l) (false::false::false::true::true::false::false::false::r)) := rfl
  have s13 : Go (direct e) 10 (R 7 (true::false::false::false::l) (false::false::false::true::true::false::false::false::r))
      (R 14 (false::true::true::true::true::true::true::false::false::false::l) (false::false::r)) := rfl
  have s14 : Go (direct e) 10 (R 14 (false::true::true::true::true::true::true::false::false::false::l) (false::false::r))
      (R 2 (true::true::false::false::l) (true::true::true::false::true::true::true::false::r)) := rfl
  have s15 : Go (direct e) 10 (R 2 (true::true::false::false::l) (true::true::true::false::true::true::true::false::r))
      (R 8 (false::false::l) (true::true::true::true::false::true::true::true::true::false::r)) := rfl
  have s16 : Go (direct e) 6 (R 8 (false::false::l) (true::true::true::true::false::true::true::true::true::false::r))
      (point 3 3 l r) := rfl
  exact ((((((((((((((((s0.plus s1).plus s2).plus s3).plus s4).plus s5).plus s6).plus s7).plus s8).plus s9).plus s10).plus s11).plus s12).plus s13).plus s14).plus s15).plus s16)

theorem boot : run (direct e) (blank 16) 166=some (view (point 3 3 [] [])) := by
  have init : view (padded [] [])=blank 16 := by
    apply Prod.ext
    · rfl
    funext i
    cases i with
    | negSucc j => exact allZero_zero 4 allZero_nil j
    | ofNat j =>
      cases j with
      | zero => rfl
      | succ j => exact allZero_zero 7 allZero_nil j
  rw [←init]
  exact iterate_sound (load e [] [])

end Direct
end TM17.Turn.Branch
#print axioms TM17.Turn.Branch.Direct.lift
#print axioms TM17.Turn.Branch.Direct.safeRun
#print axioms TM17.Turn.Branch.Direct.neverE0
#print axioms TM17.Turn.Branch.Direct.boot
