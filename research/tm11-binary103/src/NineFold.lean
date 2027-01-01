import NineRank
/-! Exact 9/10 classification, including all 64 color vectors. -/
set_option autoImplicit false
namespace TM16.Nine
open ZeroStart
abbrev S := Fin 9
abbrev T := Fin 10

def labels : Labels S := ⟨0,1,6,2,3,4,5,6,7,6,8⟩
def full : Labels T := ⟨0,1,9,2,3,4,5,6,7,9,8⟩

/-- A,B,F,G,H,I,K,L,N and optionally M. A missing action is used at the
result port K of the ten-state auxiliary counter. -/
def table {σ : Type} (q : Labels σ) (c : Code) (ret : σ) (last : Option (Instr σ)) :
    Nat → Bool → Option (Instr σ)
  | 0, b => if b == c.r then some (c.x,true,q.a) else some (c.z,true,q.k)
  | 1, b => if b == c.u then some (!c.w,true,q.b) else some (!c.u,false,q.entry)
  | 2, b => if b == c.v then some (!c.w,true,q.f) else some (c.u,false,q.m)
  | 3, b => if b == c.w then some (!c.r,false,q.h) else some (c.v,false,q.g)
  | 4, b => if b == c.z then some (c.r,false,q.i) else some (c.r,false,q.h)
  | 5, b => if b == c.x then some (c.z,true,q.l) else some (!c.x,true,q.a)
  | 6, b => if b == c.v then some (c.w,true,q.n) else last
  | 7, b => if b == c.r then some (!c.z,true,q.l) else some (c.w,true,q.f)
  | 8, b => if b == c.v then some (!c.w,true,q.n) else some (!c.w,true,q.b)
  | _, b => if b == c.w then some (c.w,true,ret) else some (!c.v,false,q.g)

def compressed (c : Code) : Rules S :=
  fun s => table labels c 8 (some (!c.v,false,3)) s.val

def separate (c : Code) (ret : T) : Rules T :=
  fun s => table full c ret none s.val

theorem bare10 (c : Code) (ret : T) : Bare (separate c ret) full c := by
  constructor <;> simp [separate,table,full]

theorem sharp10 (c : Code) : Counter (separate c 1) full c := by
  exact ⟨bare10 c 1,1,by simp [separate,table,full],(bare10 c 1).erase⟩

theorem delay10 (c : Code) (hu : c.u = !c.v) : Counter (separate c 8) full c := by
  exact ⟨bare10 c 8,8,by simp [separate,table,full],by rw [hu];exact (bare10 c 8).last⟩

theorem bare9 (c : Code) (hw : c.w = c.v) : Bare (compressed c) labels c := by
  constructor <;> simp [compressed,table,labels,hw]

theorem sharp9 (c : Code) (hw : c.w = c.v) (hu : c.u = !c.v) :
    Counter (compressed c) labels c := by
  refine ⟨bare9 c hw,8,?_,?_⟩
  · simp [compressed,table,labels,hw]
  · rw [hu];exact (bare9 c hw).last

theorem exactRank (c : Code) :
    (∃ p : Rules S, ∃ q, Counter p q c) ↔ c.w = c.v ∧ c.u = !c.v := by
  constructor
  · rintro ⟨p,q,h⟩
    exact (exactColors h (Fintype.card_fin 9)).2.2
  · rintro ⟨hw,hu⟩
    exact ⟨_,_,sharp9 c hw hu⟩

/- Triple identification traps *any* surrounding program, even if it has
many more than nine states. No assumption on the two-step wrap is needed. -/
variable {σ : Type} {P : Rules σ} {q : Labels σ} {c : Code}

theorem closed (h : Bare P q c) (e : q.entry = q.k) (f : q.m = q.k)
    (s : Gate) (b : Bool) :
    ∃ w j t, P (port q s) b = some (w,j,port q t) := by
  have hw : c.w = c.v := by
    have hv := aliases h 8 6 f
    simpa [same,twin] using hv
  have hf := forced h s b
  cases he : spec c s b with
  | some i => exact ⟨i.1,i.2.1,i.2.2,by simpa [he,conforms] using hf⟩
  | none =>
    have slots : (s = .entry ∧ b = c.w) ∨ (s = .m ∧ b = c.w) ∨
        (s = .k ∧ b = !c.v) := by
      cases s <;> simp [spec] at he ⊢
      case entry => exact he
      case m => exact he
      case k => cases hb : c.v <;> cases b <;> simp_all
      all_goals split at he <;> cases he
    have into : P q.k c.w = some (c.w,true,q.n) := by
      conv => lhs;arg 2;rw [hw]
      exact h.enterNext
    rcases slots with ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩ | ⟨rfl,rfl⟩
    · exact ⟨c.w,true,.n,by change P q.entry c.w = _;rw [e];exact into⟩
    · exact ⟨c.w,true,.n,by change P q.m c.w = _;rw [f];exact into⟩
    · have hm := h.reenter
      rw [f,hw] at hm
      exact ⟨!c.v,false,.g,hm⟩

theorem noStop (h : Bare P q c) (e : q.entry = q.k) (f : q.m = q.k)
    (s : Gate) (l r : Bits) (n : Nat) :
    ¬ Stops (tick P) ⟨port q s,l,r⟩ n := by
  induction n generalizing s l r with
  | zero =>
    obtain ⟨w,d,j,hw⟩ := closed h e f s (front r)
    rintro ⟨z,hz,hn⟩
    have eq : z = ⟨port q s,l,r⟩ := (Option.some.inj hz).symm
    rw [eq] at hn
    simp [tick,hw] at hn
  | succ n ih =>
    obtain ⟨w,d,j,hw⟩ := closed h e f s (front r)
    have step : iter (tick P) ⟨port q s,l,r⟩ 1 = some (swing l r (w,d,port q j)) := by
      change tick P _ = _
      simp [tick,hw]
    intro hz
    have rest := (stop_split step hz).2
    rw [Nat.add_sub_cancel] at rest
    cases d
    · exact ih j l.tail (front l :: w :: r.tail) rest
    · exact ih j (w :: l) r.tail rest

end TM16.Nine
#print axioms TM16.Nine.exactRank
#print axioms TM16.Nine.sharp10
#print axioms TM16.Nine.noStop
