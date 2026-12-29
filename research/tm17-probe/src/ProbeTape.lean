import ProbeSound
/-! Relate the guarded-stack checker to Tape68.lean. We cut the outgoing
actions of the observation state to test the *first* visit. The width
condition checks that neither end of the work interval was crossed. -/
set_option autoImplicit false
set_option maxHeartbeats 4000000
namespace TM17.Probe

def bit (b : Bool) : ℕ := if b then 1 else 0
def pack : Bits → ℕ
  | [] => 1
  | b::bs => 2*pack bs+bit b

theorem pack_pos (s : Bits) : 0 < pack s := by
  induction s with
  | nil => decide
  | cons b bs h => rw [pack]; omega

theorem bit_lt (b : Bool) : bit b < 2 := by cases b <;> decide

def width {k : ℕ} (x : Tape k) := x.left.length+x.right.length+1

variable {w : ℕ}
def lab (s : Fin (w+1)) := if s.val=w then 9 else s.val
def embed (x : Tape (w+1)) : C :=
  ⟨lab x.s, pack x.left, pack (x.here::x.right)⟩

theorem internal (x : Tape (w+1)) : inside (embed x)=true := by
  have a := pack_pos x.left
  have b := pack_pos x.right
  simp [inside,embed,pack]
  constructor <;> apply decide_eq_true <;> omega

theorem read (x : Tape (w+1)) : (embed x).r%2=bit x.here := by
  have := bit_lt x.here
  simp only [embed,pack]
  omega

def enc (a : Move (w+1)) := 4*lab a.2.2 + 2*bit a.2.1 + bit a.1

def code (m : Machine (w+1)) (i : ℕ) : ℕ :=
  if h : i/2 < w then
    match act m ⟨i/2,by omega⟩ (decide (i%2=1)) with
    | none => 40
    | some a => enc a
  else 40

def cut (m : Machine (w+1)) : Machine (w+1) :=
  fun s => if s.val=w then (none,none) else m s

def source (s : Fin (w+1)) (n : ℕ) : Tape (w+1) :=
  ⟨s,zero (n-1) [true,true,false],false,[]⟩

def Reports (m : Machine (w+1)) (s : Fin (w+1)) (n : ℕ) (b : Bool) :=
  ∃ (t : ℕ) (y : Tape (w+1)), Go (cut m) t (source s n) y ∧
    width y=width (source s n) ∧ y.s.val=w ∧ y.here=b

theorem enc_ok (hw : w≤9) (a : Move (w+1)) : enc a < 40 := by
  have := bit_lt a.1
  have := bit_lt a.2.1
  have := a.2.2.isLt
  unfold enc lab
  split <;> omega

theorem slot {m : Machine (w+1)} {x : Tape (w+1)} {a : Move (w+1)}
    (h : act (cut m) x.s x.here=some a) :
    x.s.val<w ∧ code m (key (embed x))=enc a := by
  have ne : x.s.val≠w := by
    intro eq
    cases e : x.here <;> simp [e,act,cut,eq] at h
  have lt : x.s.val<w := by have := x.s.isLt; omega
  have step : act m x.s x.here=some a := by simpa [act,cut,ne] using h
  refine ⟨lt,?_⟩
  have k : key (embed x)=2*x.s.val+bit x.here := by
    unfold key
    rw [read]
    simp [embed,lab,ne]
  rw [k]
  have bound := bit_lt x.here
  have mul : (2*x.s.val+bit x.here)/2=x.s.val := by omega
  have rem : decide ((2*x.s.val+bit x.here)%2=1)=x.here := by
    cases c : x.here <;> simp [bit]
  unfold code
  rw [dite_eq_left (by omega),rem]
  have e : (⟨(2*x.s.val+bit x.here)/2,by omega⟩ : Fin (w+1))=x.s := Fin.ext mul
  rw [e, step]

theorem mono (x : Tape (w+1)) (a : Move (w+1)) :
    width x ≤ width (moveTape x a) := by
  simp only [width,moveTape]
  split <;> simp <;> omega

theorem shift_ok {x : Tape (w+1)} {a : Move (w+1)}
    (h : width (moveTape x a)=width x) :
    shift (embed x) (enc a)=embed (moveTape x a) := by
  obtain ⟨s,l,c,r⟩ := x
  obtain ⟨b,d,q⟩ := a
  have bc := bit_lt c
  have bb := bit_lt b
  cases d
  · cases l with
    | nil => simp [width,moveTape] at h
    | cons v l =>
      have bv := bit_lt v
      have e : bit false=0 := rfl
      unfold shift
      rw [ite_eq_left (by unfold enc; dsimp only; omega)]
      simp only [embed,enc,moveTape,pack,Bool.false_eq_true,↓reduceIte,
        List.tail_cons,List.getElem?_cons_zero,Option.getD_some]
      simp only [C.mk.injEq]
      omega
  · cases r with
    | nil => simp [width,moveTape] at h
    | cons v r =>
      have bv := bit_lt v
      have e : bit true=1 := rfl
      unfold shift
      rw [ite_eq_right (by unfold enc; dsimp only; omega)]
      simp only [embed,enc,moveTape,pack,↓reduceIte,
        List.tail_cons,List.getElem?_cons_zero,Option.getD_some]
      simp only [C.mk.injEq]
      omega


theorem first {m : Machine (w+1)} {x y : Tape (w+1)} {t : ℕ}
    (h : Go m (t+1) x y) : ∃ a, act m x.s x.here=some a ∧ Go m t (moveTape x a) y := by
  have e (i : ℕ) : iterate m x (i+1)=
      (finiteStep m x).bind (fun z => iterate m z i) := by
    induction i with
    | zero =>
      change finiteStep m x = (finiteStep m x).bind (fun z => some z)
      cases finiteStep m x <;> rfl
    | succ i ih =>
      change (iterate m x (i+1)).bind (finiteStep m)=
        (finiteStep m x).bind (fun z => (iterate m z i).bind (finiteStep m))
      rw [ih]
      cases finiteStep m x <;> rfl
  unfold Go at h
  rw [e] at h
  change ((act m x.s x.here).map (moveTape x)).bind _=some y at h
  cases eq : act m x.s x.here with
  | none => rw [eq] at h; contradiction
  | some a => rw [eq] at h; exact ⟨a,rfl,h⟩

theorem wide {m : Machine (w+1)} {x y : Tape (w+1)} {t : ℕ}
    (h : Go m t x y) : width x ≤ width y := by
  induction t generalizing x with
  | zero =>
    change some x=some y at h
    cases h; exact le_rfl
  | succ t ih =>
    obtain ⟨a,_,g⟩ := first h
    exact (mono x a).trans (ih g)

theorem run_ok {m : Machine (w+1)} {x y : Tape (w+1)} {t : ℕ} (hw : w≤9)
    (h : Go (cut m) t x y) (eq : width y=width x) (e : y.s.val=w) :
    Trial (code m) (bit y.here) t (embed x) := by
  induction t generalizing x with
  | zero =>
    change some x=some y at h
    cases h
    rw [Trial]
    exact ⟨internal y, by simp [embed,lab,e], read y⟩
  | succ t ih =>
    obtain ⟨a,inst,g⟩ := first h
    obtain ⟨lt,atSlot⟩ := slot inst
    have le := mono x a
    have hi := wide g
    have size : width (moveTape x a)=width x := by omega
    rw [Trial,atSlot,shift_ok size]
    refine ⟨internal x,?_,enc_ok hw a,ih g (by omega)⟩
    simp only [embed,lab,ite_eq_right (Nat.ne_of_lt lt)]
    omega

theorem packZero (n : ℕ) (l : Bits) : pack (zero n l)=2^n * pack l := by
  induction n with
  | zero => simp [zero,rep_zero]
  | succ n ih =>
    change pack (false::zero n l)=_
    rw [pack,ih,pow_succ]
    change 2*(2^n*pack l)+0=_
    simp only [Nat.add_zero]
    ac_rfl

theorem init_ok {s : Fin (w+1)} (hw : 7<w) (hs : s.val=1)
    {n : ℕ} (hn : 1≤n) : embed (source s n)=start n := by
  simp only [embed,source,start,lab,hs,ite_eq_right (by omega : 1≠w),packZero,C.mk.injEq]
  refine ⟨trivial,?_,rfl⟩
  have e : n+2=n-1+3 := by omega
  rw [e,pow_add]
  change 2^(n-1)*11=2^(n-1)*8+3*2^(n-1)
  omega

theorem reports_ok {s : Fin (w+1)} {m : Machine (w+1)} {n : ℕ} {b : Bool}
    (hw : 7<w) (small : w≤9) (hs : s.val=1) (hn : 1≤n)
    (h : Reports m s n b) : Gives (code m) n (bit b) := by
  obtain ⟨t,y,path,eq,e,rfl⟩ := h
  have v := run_ok small path eq e
  rw [init_ok hw hs hn] at v
  exact ⟨_,v⟩

end TM17.Probe
#print axioms TM17.Probe.reports_ok
