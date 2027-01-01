import PortProbe
/-! The upper bound uses Verify11's table. The standard trial begins
at B, after the sparse input has been read. No input translation
hypothesis is needed in the minimum theorem. -/
set_option autoImplicit false
namespace TM16.Port
open ZeroStart TM16.Nine

abbrev Q := Fin 11
def rows : Q → Option (Instr Q) × Option (Instr Q)
  | 0 => (some (false,true,8),some (true,true,1))
  | 1 => (some (false,true,7),some (false,true,1))
  | 2 => (some (true,true,2),some (true,false,9))
  | 3 => (none,some (true,true,0))
  | 4 => (some (false,false,9),some (true,true,4))
  | 5 => (some (false,false,6),some (true,false,5))
  | 6 => (some (true,false,0),some (true,false,6))
  | 7 => (some (false,true,3),some (false,true,10))
  | 8 => (some (false,true,4),some (true,true,8))
  | 9 => (some (false,true,2),some (false,false,5))
  | _ => (some (true,true,2),some (true,true,10))

def verify : Rules Q := fun i b => if b then (rows i).2 else (rows i).1
def roles : Labels Q := ⟨1,2,9,4,5,6,0,7,8,9,10⟩
def color : Code := ⟨false,false,false,true,true,false⟩

theorem basic : Bare verify roles color := by constructor <;> rfl
theorem core11 : Core verify roles color := by constructor <;> rfl

theorem drift (l : Bits) (t : ℕ) :
    ¬ Stops (tick verify) ⟨2,l,[]⟩ t := by
  induction t generalizing l with
  | zero =>
    rintro ⟨b,hb,h⟩
    rw [show b = ⟨2,l,[]⟩ from (Option.some.inj hb).symm] at h
    cases h
  | succ t ih =>
    intro hs
    have step : iter (tick verify) ⟨2,l,[]⟩ 1 = some ⟨2,true::l,[]⟩ := rfl
    have rest := (stop_split step hs).2
    rw [Nat.add_sub_cancel] at rest
    exact ih _ rest

theorem exactStop (n : ℕ) (big : 2 ≤ n) (l : Bits) :
    (∃ t, Stops (tick verify) (probe roles color n l []) t) ↔ ¬ n.Prime := by
  obtain ⟨a,s,hit,_,t,ht⟩ := fullTrial core11 n (n-2) 0 l [] (by omega) (by omega)
  change iter (tick verify) (probe roles color n l []) t = _ at ht
  rw [hit.prime]
  cases a with
  | zero =>
    let u := color.z :: ZeroStart.guard color s l
    have endRun : iter (tick verify) (atK roles color 0 0 s l []) 7 =
        some ⟨2,true::false::false::true::false::u,[]⟩ := rfl
    constructor
    · rintro ⟨v,hv⟩
      exact False.elim (drift _ _ (stop_split (followed ht endRun) hv).2)
    · intro h
      exact False.elim (h rfl)
  | succ k =>
    have die : Stops (tick verify) (atK roles color (k+1) 0 s l []) 1 := by
      unfold atK trail
      rw [pad_s color.u k]
      exact ⟨_,rfl,rfl⟩
    exact iff_of_true ⟨_,stop_join ht die⟩ (by omega)

theorem exactSize :
    IsLeast {j : ℕ | ∃ (P : Rules (Fin j)) (q : Labels (Fin j)) (c : Code),
      Bare P q c ∧ Detects P q c} 11 := by
  refine ⟨⟨verify,roles,color,basic,fun n hn => exactStop n hn []⟩,?_⟩
  rintro j ⟨P,q,c,h,d⟩
  simpa using needs11 h d

end TM16.Port
#print axioms TM16.Port.exactStop
#print axioms TM16.Port.exactSize
