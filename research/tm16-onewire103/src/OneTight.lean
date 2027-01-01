import OneEarly
/-! Matching windows must include the actual alarm time.
No time-independent predicate of fewer consecutive samples on the same
line can be sound and trigger at a real alarm. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 4096
namespace QuickStream.Wire
open ZeroStart

def pastTest (l : List Letter) : Bool :=
  !(event l 6) ||
    (((l.drop 1).map rd == (rWord.take 7)) &&
     ((l.drop 1).map wr == (wWord.take 7)) &&
     ((l.drop 1).map mv == (dWord.take 7)))

theorem pastCert : certified 8 pastTest := by unfold certified;decide +kernel

theorem past (j : Nat) (h : alarm (trace (j+7))) :
    sample readBit (j+1) 7=rWord.take 7 ∧ sample ink (j+1) 7=wWord.take 7 ∧
    sample right (j+1) 7=dWord.take 7 := by
  have u := useCheck pastCert j
  have e : event (window j 8) 6=true := (eventIff j 8 6 (by decide)).mpr h
  unfold pastTest at u
  rw [e,show (window j 8).drop 1=window (j+1) 7 from rfl,
    project rd readBit (fun _ => rfl),project wr ink (fun _ => rfl),
    project mv right (fun _ => rfl)] at u
  simpa only [Bool.not_true,Bool.false_or,Bool.and_eq_true,beq_iff_eq,and_assoc] using u

theorem future (t : Nat) (h : alarm (trace t)) :
    sample readBit (t+1) 6=rWord.drop 7 ∧ sample ink (t+1) 6=wWord.drop 7 ∧
    sample right (t+1) 6=dWord.drop 7 := by
  obtain ⟨n,b,e,_⟩ := decode h
  have eq := eventChunk b.1 e
  let r := pad true (n-3+1) [false,false,false]
  let u1 : QZ := ⟨2,[false,false,false,false],false::r⟩
  let u2 : QZ := ⟨0,[false,false,false],false::false::r⟩
  let u3 : QZ := ⟨5,[false,false],false::true::false::r⟩
  let u4 : QZ := ⟨5,[true,false,false],true::false::r⟩
  let u5 : QZ := ⟨12,[false,false],true::true::false::r⟩
  let u6 : QZ := ⟨6,[false],false::true::true::false::r⟩
  have h1 : trace (t+1)=frame u1 := moveBy eq 1 rfl
  have h2 : trace (t+2)=frame u2 := moveBy h1 1 rfl
  have h3 : trace (t+3)=frame u3 := moveBy h2 1 rfl
  have h4 : trace (t+4)=frame u4 := moveBy h3 1 rfl
  have h5 : trace (t+5)=frame u5 := moveBy h4 1 rfl
  have h6 : trace (t+6)=frame u6 := moveBy h5 1 rfl
  let r6 := [point (t+1),point (t+2),point (t+3),point (t+4),point (t+5),point (t+6)]
  have w : window (t+1) 6=r6 := rfl
  rw [←project rd readBit (fun _ => rfl),←project wr ink (fun _ => rfl),
    ←project mv right (fun _ => rfl),w]
  unfold r6 point
  rw [h1,h2,h3,h4,h5,h6]
  exact ⟨rfl,rfl,rfl⟩

theorem sampleAdd (s : Sig) (t a b : Nat) :
    sample s t (a+b)=sample s t a ++ sample s (t+a) b := by
  induction a generalizing t with
  | zero => rw [Nat.zero_add]; rfl
  | succ a ih =>
    rw [Nat.succ_add,sample,sample,ih,show t+1+a=t+(a+1) by omega]
    rfl

theorem sampleSize (s : Sig) (t n : Nat) : (sample s t n).length=n := by
  induction n generalizing t with
  | zero => rfl
  | succ n ih => rw [sample,List.length_cons,ih]

theorem slice (s : Sig) (t n i k : Nat) (lim : i+k ≤ n) :
    ((sample s t n).drop i).take k=sample s (t+i) k := by
  obtain ⟨j,rfl⟩ : ∃ j, n=i+(k+j) := ⟨n-(i+k),by omega⟩
  rw [sampleAdd s t i,sampleAdd s (t+i) k]
  have drop (l r : Bits) (h : l.length=i) : (l++r).drop i=r := by
    rw [←h,List.drop_left]
  have take (l r : Bits) (h : l.length=k) : (l++r).take k=l := by
    rw [←h,List.take_left]
  rw [drop _ _ (sampleSize _ _ _),take _ _ (sampleSize _ _ _)]

theorem context13 (t : Nat) (h : alarm (trace t)) :
    sample readBit (t-6) 13=rWord ∧ sample ink (t-6) 13=wWord ∧
    sample right (t-6) 13=dWord := by
  have lo : 7 ≤ t := by
    by_contra! lt
    exact bootTime.2 t (by omega) h
  obtain ⟨j,rfl⟩ : ∃ j, t=j+7 := ⟨t-7,by omega⟩
  obtain ⟨pr,pw,pd⟩ := past j h
  obtain ⟨fr,fw,fd⟩ := future (j+7) h
  rw [show j+7-6=j+1 by omega,show 13=7+6 by rfl,
    sampleAdd readBit,sampleAdd ink,sampleAdd right,pr,pw,pd,fr,fw,fd]
  exact ⟨rfl,rfl,rfl⟩

theorem earlyNo (u : Nat) (le : u ≤ 432) : ¬ alarm (trace u) := by
  intro a
  obtain ⟨n,b,_,h⟩ := decode a
  have h' := Deletion.lower b
  nlinarith

def Short (s : Sig) (k : Nat) := ∀ (l r : Nat), l+r+1 ≤ k →
  ∀ f : Bits → Prop, (∀ i, f (sample s i (l+r+1)) → alarm (trace (i+l))) →
    ∀ t, ¬f (sample s t (l+r+1))

theorem shorter (s : Sig) (k : Nat) (w : Bits) (small : k ≤ 7)
    (early : Copies s k w) (ctx : ∀ t, alarm (trace t) → sample s (t-6) 13=w) :
    Short s k := by
  intro l r size f sound t yes
  have h := sound t yes
  have lt : 6 ≤ t+l := by
    by_contra! a
    exact earlyNo _ (by omega) h
  obtain ⟨u,hu,a⟩ := early (6-l) (by omega)
  rw [←ctx _ h,slice _ _ _ _ _ (by omega),show t+l-6+(6-l)=t by omega] at a
  have eq := congrArg (List.take (l+r+1)) a
  have trim (i : Nat) : (sample s i k).take (l+r+1)=sample s i (l+r+1) :=
    slice s i k 0 (l+r+1) (by omega)
  rw [trim,trim] at eq
  exact earlyNo (u+l) (by omega) (sound u (by rwa [eq]))

theorem tight : Short readBit 7 ∧ Short ink 6 ∧ Short right 7 :=
  ⟨shorter _ _ _ (by decide) earlyRun.1 (fun t h => (context13 t h).1),
   shorter _ _ _ (by decide) earlyRun.2.1 (fun t h => (context13 t h).2.1),
   shorter _ _ _ (by decide) earlyRun.2.2 (fun t h => (context13 t h).2.2)⟩

end QuickStream.Wire
#print axioms QuickStream.Wire.context13
#print axioms QuickStream.Wire.tight
