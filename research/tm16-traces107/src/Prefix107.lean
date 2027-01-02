import Catalog107
import TmGoldbach17BlankSearch
/-! No control states or input bits are observed. We compare only
(written symbol, movement) on blank tape, in the specified order. -/
set_option autoImplicit false
set_option maxHeartbeats 160000000
set_option maxRecDepth 65000
namespace Shape107
open ZeroStart
abbrev S := Fin 16
abbrev Z := Zipper S
def ix (j : ℕ) : S := ⟨j%16,Nat.mod_lt _ (by decide)⟩
def op (v : ℕ) (s : S) (b : Bool) : Instr S :=
  let u := slot v (2*s.val+b.toNat)
  (u/32==1,u/16%2==1,ix (u%16))
def model (v : ℕ) : Table := fun s b => some (op v s b)
def arc (v : ℕ) (e : S → S) (m : Table) :=
  ∀ s b, m (e s) b=some ((op v s b).1,(op v s b).2.1,e (op v s b).2.2)
def Same (m : Table) (s : S) (v : ℕ) :=
  ∃ e : S → S, Function.Bijective e ∧ e 0=s ∧ arc v e m

theorem translates {m : Table} (c : Classified m) :
    ∃ v : Fin 9, ∃ e : S → S, Function.Bijective e ∧ arc v e m := by
  obtain ⟨v,k,h,⟨inj,sur⟩,r⟩ := c
  have a : v<9 := of_decide_eq_true h
  let e : S → S := fun s => k s.val
  refine ⟨⟨v,a⟩,e,⟨fun i j p => Fin.ext (inj _ _ i.isLt j.isLt p),?_⟩,?_⟩
  · intro s
    obtain ⟨i,l,p⟩ := sur s
    exact ⟨⟨i,l⟩,p.symm⟩
  intro s b
  let j := 2*s.val+b.toNat
  have q : b.toNat≤1 := by cases b <;> decide
  have l : j<32 := by unfold j;omega
  have shr : j/2=s.val := by unfold j;omega
  have bit : (j%2==1)=b := by unfold j; cases b <;> simp
  have used : ∀ v : Fin 9, ∀ j : Fin 32, slot v j≠64 := by decide +kernel
  have g : slot v j≠64 := used ⟨v,a⟩ ⟨j,l⟩
  have p := r j l
  rw [Entry,shr,bit,readSlot,ite_eq_right g] at p
  simpa [op,e,ix,j] using p

-- At t=230 the reference action writes zero and goes left.
def ink (i : ℕ) := if i=246 then false else writeBit sample i
def right (i : ℕ) := if i=246 then false else direction sample i
def check (m : Table) (z : Z) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 => match m z.state (front z.fore) with
    | none => false
    | some (w,d,q) => (w==ink i) && (d==right i) &&
        check m (swing z.back z.fore (w,d,q)) (i+1) n
def plays (m : Table) (s : S) (n : ℕ) := check m (seed s) 16 n=true

def reads (l r : Bits) (i : ℕ) : ℕ → Bool
  | 0 => true
  | n+1 =>
    let z := swing l r (ink i,right i,(0 : S))
    (front r==readBit sample i) && (digit sample i != 8) &&
      reads z.back z.fore (i+1) n
theorem blankReads : reads [] [] 16 230=true := by decide +kernel

theorem takeSteps {m : Table} {i n : ℕ} {z : Z}
    (h : check m z i n=true) (bound : i+n≤246) (r : reads z.back z.fore i n=true) :
    ∃ q : Q, q i=z.state ∧ ∀ j, i≤j → j < i+n →
      m (q j) (readBit sample j)=answer sample j (q (j+1)) := by
  induction n generalizing i z with
  | zero => exact ⟨fun _ => z.state,rfl,fun _ a b => by omega⟩
  | succ n ih =>
    rw [check] at h
    rw [reads] at r
    cases g : m z.state (front z.fore) with
    | none => simp [g] at h
    | some a =>
      obtain ⟨w,d,u⟩ := a
      simp only [g,Bool.and_eq_true,beq_iff_eq] at h
      obtain ⟨⟨hw,hd⟩,h⟩ := h
      subst w d
      simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at r
      have rp : ∀ v : S, let y := swing z.back z.fore (ink i,right i,v)
                         reads y.back y.fore (i+1) n=true := by
        intro v
        dsimp only
        cases b : right i <;> simpa only [swing,b,Bool.false_eq_true,ite_true,ite_false] using r.2
      obtain ⟨q,e,b⟩ := ih h (by omega) (rp u)
      refine ⟨fun j => if j=i then z.state else q j,by simp,?_⟩
      intro j a k
      by_cases j0 : j=i
      · subst j
        have a1 : (swing z.back z.fore (ink i,right i,u)).state=u := by
          unfold swing;split <;> rfl
        simp only [ite_true,ite_eq_right (show i+1≠i by omega),e,a1,←r.1.1,g,
          answer,ite_eq_right r.1.2]
        simp [ink,right,show i≠246 by omega]
      · simp only [ite_eq_right j0,ite_eq_right (show j+1≠i by omega)]
        exact b j (by omega) (by omega)

theorem smaller (m : Table) (z : Z) (i n k : ℕ) (l : k≤n) (h : check m z i n=true) :
    check m z i k=true := by
  induction k generalizing i z n with
  | zero => rfl
  | succ k ih =>
    cases n with
    | zero => omega
    | succ n =>
      rw [check] at h ⊢
      cases g : m z.state (front z.fore) with
      | none => simp [g] at h
      | some a =>
        obtain ⟨w,d,q⟩ := a
        simp only [g,Bool.and_eq_true] at h ⊢
        exact ⟨h.1,ih _ _ _ (by omega) h.2⟩

theorem project {v : ℕ} {e : S → S} {m : Table} (a : arc v e m) (s : S)
    (l r : Bits) (i n : ℕ) :
    check m ⟨e s,l,r⟩ i n=check (model v) ⟨s,l,r⟩ i n := by
  induction n generalizing i s l r with
  | zero => rfl
  | succ n ih =>
    rw [check,check]
    simp only [model, a s (front r)]
    cases op v s (front r) with
    | mk w v =>
      obtain ⟨d,q⟩ := v
      cases d <;> simp only [swing,Bool.false_eq_true,ite_true,ite_false,ih]

theorem launch : ∀ v : Fin 9, ∀ s : S, check (model v) (seed s) 16 2=true → s=0 := by
  decide +kernel
theorem tests : ∀ v : Fin 9,
    check (model v) (seed 0) 16 230=true ∧
    (check (model v) (seed 0) 16 231=true ↔ v.val<8) := by decide +kernel

theorem list230 {m : Table} {s : S} (h : plays m s 230) : ∃ v : Fin 9, Same m s v := by
  obtain ⟨q,_,g⟩ := takeSteps h (by decide) blankReads
  have c : Consistent sample m q := by
    intro i r
    have x := of_decide_eq_true r
    exact g i x.1 x.2.1
  obtain ⟨v,e,f,a⟩ := translates (identify c)
  obtain ⟨k,rfl⟩ := f.2 s
  have j := smaller m (seed (e k)) 16 230 2 (by decide) h
  rw [seed,project a] at j
  have w := launch v k j
  subst k
  exact ⟨v,e,f,rfl,a⟩

theorem prefix230 (m : Table) (s : S) :
    plays m s 230 ↔ ∃ v : Fin 9, Same m s v := by
  refine ⟨list230,?_⟩
  rintro ⟨v,e,_,rfl,a⟩
  unfold plays seed
  rw [project a]
  exact (tests v).1

theorem prefix231 (m : Table) (s : S) :
    plays m s 231 ↔ ∃ v : Fin 8, Same m s v := by
  constructor
  · intro h
    obtain ⟨v,e,f,rfl,a⟩ := list230 (smaller m (seed s) 16 231 230 (by decide) h)
    unfold plays seed at h
    rw [project a] at h
    have b := (tests v).2.mp h
    exact ⟨⟨v.val,b⟩,e,f,rfl,a⟩
  · rintro ⟨v,e,_,rfl,a⟩
    unfold plays seed
    rw [project a]
    exact (tests ⟨v.val,by omega⟩).2.mpr v.isLt
end Shape107
#print axioms Shape107.prefix230
#print axioms Shape107.prefix231
