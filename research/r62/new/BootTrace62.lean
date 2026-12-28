import BootClock62
import BootTrace58
/-! The wipe is a real change on the absolute input tape. -/
set_option autoImplicit false
set_option maxHeartbeats 3500000
set_option maxRecDepth 12000
namespace Goldbach18.Port56.Wipe62
open Strip58
variable {a b c i n : ℕ} {f : ℕ → Seed55.A 18}

def source (b : ℕ) := pairTape (14 : Fin 18) 2 (b+2) [false] [false,false]
def eye (t : Tape 18) := (t.s,t.here)
def here (x : Seed55.A 18) := (x.q,x.tape x.p)

lemma look (w : Trace tm 14 2 (b+2) a c n f) (h : i ≤ n) (u : ∃ v, Go tm i (source b) v) :
    (iterate tm (source b) i).map eye=some (here (f i)) := by
  have t : run tm (view (source b)) i = some (Seed55.view (f i)) := by
    clear u
    induction i with
    | zero =>
      rw [w.src,source,view_pairTape (allZero_cons allZero_nil) (allZero_cons (allZero_cons allZero_nil))]
      rfl
    | succ i ih =>
      rw [run_add,ih (by omega)]
      exact (w.path i h).act_eq
  obtain ⟨v,g⟩ := u
  rw [show iterate tm (source b) i=some v from g]
  have z := Option.some.inj ((iterate_sound g).symm.trans t)
  have e := congrArg (fun cfg : Config 18 => (cfg.1,cfg.2 0)) z
  exact congrArg some (by simpa [eye,here,Seed55.view,view] using e)

lemma opening (w : Trace tm 14 2 (b+2) a c n f) (h : 9 ≤ n) :
    (f 9).p = 7 := by
  have d (i : ℕ) (u : i<9) :
      (f (i+1)).p = (f i).p + (if i=3 then -1 else 1) := by
    let motion (x : Fin 18 × Bool) := (act tm x.1 x.2).map (fun y => Twin33.dir y.2.1)
    have v : ((iterate tm (source b) i).map eye).bind motion =
        some (if i=3 then -1 else 1) := by
      interval_cases i <;> rfl
    have g : ∃ t, Go tm i (source b) t :=
      ⟨(iterate tm (source b) i).getD (source b),by interval_cases i <;> rfl⟩
    rw [look w (by omega) g] at v
    obtain ⟨_,u',t,m,_⟩ := w.path i (by omega)
    change (act tm (f i).q ((f i).tape (f i).p)).map _ = _ at v
    rw [t] at v
    exact m.trans (congrArg _ (Option.some.inj v))
  have k := w.start
  have l (i : ℕ) (z : i≤9) : (f i).p=(i:ℤ)-(if i≤3 then 0 else 2) := by
    induction i with
    | zero => simpa using k
    | succ i ih =>
      rw [d i z,ih (by omega)]
      split_ifs <;> omega
  exact (l 9 le_rfl).trans rfl

def prev := front (one 3 [false,false])
lemma reading (j : ℕ) (hj : j < b) (w : Trace tm 14 2 (b+2) a c n f)
    (h : 9+j ≤ n) : here (f (9+j)) = (parity j,true) := by
  obtain ⟨d,rfl⟩ : ∃ d, b=j+(d+1) := ⟨b-j-1,by omega⟩
  have s : Go tm 9 (source (j+(d+1)))
      (R (parity 0) prev (one (j+(d+1)) [false,false,false])) := rfl
  unfold one at s
  rw [←rep_add] at s
  have x := wipe j 0 prev (one (d+1) [false,false,false])
  rw [Nat.zero_add] at x
  have u := s.plus x
  have g := look w h ⟨_,u⟩
  unfold Go at u
  rw [u] at g
  exact (Option.some.inj g).symm

theorem sweep (w : Trace tm 14 2 (b+2) a c n f) (sz : 9+b ≤ n)
    (j : ℕ) (hj : j < b) :
    (f (9+j)).p=7+(j:ℤ) ∧ erase f (9+j) ∧ (f (9+j+1)).p=7+(j:ℤ)+1 := by
  have g := reading j hj w (by omega)
  unfold here at g
  obtain ⟨s,x⟩ := Prod.mk.inj g
  obtain ⟨y,d,h,m,t⟩ := w.path (9+j) (by omega)
  have v : act tm (parity j) true=some (false,true,parity (j+1)) := by
    unfold parity
    split_ifs <;> first | rfl | omega
  rw [s,x,v] at h
  obtain ⟨rfl,h'⟩ := Prod.mk.inj (Option.some.inj h)
  obtain ⟨rfl,_⟩ := Prod.mk.inj h'
  have z : (f (9+j)).p=7+(j:ℤ) := by
    cases j with
    | zero => exact opening w (by omega)
    | succ j =>
      have p := (sweep w sz j (by omega)).2.2
      rw [←Nat.add_assoc,p];omega
  exact ⟨z,⟨x,by rw [t,ite_eq_left rfl]⟩,by rw [m,z];rfl⟩
termination_by j

theorem absolute (b : ℕ) (h : Wheel57.sieve (b+2)) :
    ∃ f, Trace tm 14 2 (b+2) (2+(b+2)) 2 (6*(2+(b+2))+16) f ∧
      ∀ j, j < b → (f (9+j)).p=7+(j:ℤ) ∧ erase f (9+j) := by
  obtain ⟨f,w⟩ := record (sync le_rfl (by omega) (by decide) h)
  exact ⟨f,w,fun j hj =>
    (sweep w (by omega) j hj).imp id (fun g => g.1)⟩

theorem falseFamily (i : ℕ) :
    ¬(25+30*i).Prime ∧ ¬drops rows 2 (25+30*i) ∧
    ∃ f, Trace tm 14 2 (25+30*i) (27+30*i) 2 (178+180*i) f ∧
      ∀ j, j < 23+30*i → (f (9+j)).p=7+(j:ℤ) ∧ erase f (9+j) := by
  refine ⟨(onOrbit i).1,(exactDrop le_rfl (by omega)).not.mpr (by unfold Wheel57.sieve;omega),?_⟩
  have v := absolute (23+30*i) (by unfold Wheel57.sieve;omega)
  rw [show 23+30*i+2=25+30*i by omega,show 2+(25+30*i)=27+30*i by omega,
      show 6*(27+30*i)+16=178+180*i by omega] at v
  exact v

end Goldbach18.Port56.Wipe62
#print axioms Goldbach18.Port56.Wipe62.sweep
#print axioms Goldbach18.Port56.Wipe62.absolute
#print axioms Goldbach18.Port56.Wipe62.falseFamily
