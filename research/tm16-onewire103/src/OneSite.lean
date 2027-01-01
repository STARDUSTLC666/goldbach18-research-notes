import OneTight
/-! No single tape site, however far from the head, can distinguish
an alarm from all ordinary visits to state M. The site is unrestricted. -/
set_option autoImplicit false
set_option maxHeartbeats 4400000
namespace QuickStream.Site
open ZeroStart ZeroStart.Glory ZeroStart.Ascent ZeroStart.Ascent.S

theorem descendTo (m j : Nat) (l r : Bits) (h : 2*j ≤ m) :
    Path old (trial marks code m 0 l r) (trial marks code (m-j) j l r) := by
  induction j with
  | zero => exact ZeroStart.Path.refl _ _
  | succ j ih =>
    apply (ih (by omega)).trans
    have path := testRemainder core (m-j) j l r
    rw [Nat.mod_eq_of_lt (by omega : j < m-j+1)] at path
    apply path.trans
    apply (readResult core j (m-j-j) (j+1) l r).trans
    rw [show m-j-j=m-j-j-1+1 by omega]
    have step := reduceBound core j (m-j-j-1) (j+1) l r
    rw [show j+(m-j-j-1)=m-(j+1) by omega] at step
    exact step

def stretch (i : Nat) (l r : Bits) : Z :=
  ⟨M,pad true 2 (false::pad true (i+1) (false::guard code 0 l)),
    true::true::pad true i (false::r)⟩

theorem stretchPath (i : Nat) (l r : Bits) :
    Path old (trial marks code (4+2*i) 0 l r) (stretch i l r) := by
  have d := descendTo (4+2*i) (i+1) l r (by omega)
  rw [show 4+2*i-(i+1)=i+3 by omega] at d
  apply d.trans
  apply (launch core (i+3) (i+1) l r).trans
  have h := orbit core (i+3) i 1 l r
  rw [show 1+i=i+1 by omega,Nat.mod_eq_of_lt (by omega : i < i+3+1),
    show i+3-i=3 by omega] at h
  apply h.trans
  apply (depart core i 3 (i+1) 0 l r).trans
  unfold forward
  apply (across core.advance 3 _ _).trans
  apply (left1 core.turn _ _).trans
  exact ZeroStart.Path.refl _ _

def extra (i : Nat) := stretch i [false] [true,false]
theorem fromEntry (i : Nat) :
    Path old (entry (rowN i) [] []) (extra i) := by
  have p : Path old (point (rowN i-2) 2 [] []) (extra i) := by
    unfold point
    rw [show rowN i-2-2=4+2*i by unfold rowN;omega]
    exact stretchPath _ _ _
  obtain ⟨d,h⟩ := p
  match d with
  | 0 => exact absurd (congrArg Zipper.state (Option.some.inj h)) (show B≠M by decide)
  | 1 => exact absurd (congrArg Zipper.state (Option.some.inj h)) (show C≠M by decide)
  | k+2 =>
    rw [Nat.add_comm,iter_add,enter _ (bigRow i)] at h
    exact ⟨k,h⟩

theorem longOnes (i : Nat) :
    ∃ t, (trace t).1=12 ∧ ¬alarm (trace t) ∧ (trace t).2 (Int.ofNat i)=true := by
  obtain ⟨T,R,c⟩ := clock
  obtain ⟨d,h⟩ := fromEntry i
  have ce : cutState (extra i) := by
    constructor <;> intro e <;> change M=_ at e <;> contradiction
  obtain ⟨t,q,_⟩ := compressed _ _ _ (entrySafe _ _ _) ce h
  have a : trace (T i+t)=pic (extra i) := by
    have u := c.cut i
    unfold trace at *
    rw [runAdd,u]
    exact q.1
  refine ⟨T i+t,?_⟩
  rw [a]
  refine ⟨rfl,(fun x => by cases x.2.1),?_⟩
  change (true::true::pad true i [false,true,false]).getD i false=true
  have e := ones (i+2) i [false,true,false] (by omega)
  rw [pad_s true (i+1),pad_s true i] at e
  exact e

theorem earlyM :
    trace 3=frame ⟨12,[],[true,true]⟩ ∧
    (trace 25).1=12 ∧ (trace 25).2 1=false := by
  have e : trace 0=frame z0 := by
    change start=frame z0
    refine Prod.ext rfl ?_
    funext i
    cases i <;> simp [frame,z0,cells,start]
  have a : trace 7=frame z7 := Wire.moveBy e 7 rfl
  have b : trace 14=frame z14 := Wire.moveBy a 7 rfl
  have d : trace 21=frame z21 := Wire.moveBy b 7 rfl
  refine ⟨Wire.moveBy e 3 rfl,?_⟩
  rw [show 25=21+4 by rfl,Wire.moveBy d 4 rfl]
  exact ⟨rfl,rfl⟩

theorem zeroAt (j : Int) :
    ∃ t, (trace t).1=12 ∧ ¬alarm (trace t) ∧ (trace t).2 j=false := by
  cases j with
  | negSucc i =>
    exact ⟨3,by rw [earlyM.1];rfl,Wire.earlyNo _ (by decide),
      by rw [earlyM.1];change ([] : Bits).getD i false=false;simp⟩
  | ofNat i =>
    match i with
    | 0 =>
      obtain ⟨t,b,e,h⟩ := Deletion.coverage 12 false
      exact ⟨t,e,Wire.earlyNo _ (by omega),h⟩
    | 1 => exact ⟨25,earlyM.2.1,Wire.earlyNo _ (by decide),earlyM.2.2⟩
    | i+2 =>
      exact ⟨3,by rw [earlyM.1];rfl,Wire.earlyNo _ (by decide),
        by rw [earlyM.1];change ([] : Bits).getD i false=false;simp⟩

theorem sameSite (j : Int) (t : Nat) (a : alarm (trace t)) :
    ∃ u, (trace u).1=(trace t).1 ∧ ¬alarm (trace u) ∧ (trace u).2 j=(trace t).2 j := by
  rw [a.1]
  cases eq : (trace t).2 j with
  | false => exact zeroAt j
  | true =>
    cases j with
    | ofNat i => exact longOnes i
    | negSucc i =>
      obtain ⟨n,_,h,_⟩ := decode a
      rw [h] at eq
      simp [output] at eq
      omega

theorem impossible (j : Int) (test : Fin 16 → Bool → Prop)
    (safeTest : ∀ t, test (trace t).1 ((trace t).2 j) → alarm (trace t)) :
    ∀ t, ¬test (trace t).1 ((trace t).2 j) := by
  intro t y
  obtain ⟨u,e,b,z⟩ := sameSite j t (safeTest t y)
  exact b (safeTest u (by rwa [e,z]))

end QuickStream.Site
#print axioms QuickStream.Site.longOnes
#print axioms QuickStream.Site.sameSite
#print axioms QuickStream.Site.impossible
