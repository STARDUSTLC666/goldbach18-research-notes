import FlowDip57
set_option autoImplicit false
set_option maxHeartbeats 6400000
namespace New18.Room.Flow57
open Head Rotor34 Flow41 Orbit31 Flow54 Flow55 Flow56 Finset
variable {i j k t u a b n m r s p q x T : ℕ}


variable {X Y Z : Conf} {U V W : Tape}

def bits (X : Conf) : ℕ → Tape
  | 0 => []
  | n+1 => X.h :: bits (step X) n

lemma bits_add (X : Conf) (n m : ℕ) :
    bits X (n+m) = bits X n ++ bits (run step X n) m := by
  induction n generalizing X with
  | zero => rw [Nat.zero_add];rfl
  | succ n ih =>
    rw [Nat.succ_add,bits,bits,ih,show n+1=1+n by omega,run_add]
    rfl

structure TraceBits (X : Conf) (W : Tape) (Y : Conf) : Prop where
  seen : bits X W.length=W
  endAt : run step X W.length=Y

lemma TraceBits.next (a : TraceBits X U Y) (b : TraceBits Y V Z) :
    TraceBits X (U++V) Z := by
  constructor
  · rw [List.length_append,bits_add,a.seen,a.endAt,b.seen]
  rw [List.length_append,run_add,a.endAt,b.endAt]

lemma singleR {c d : State} {e f : Bool} (u : action c e=(f,true,d)) (l r : Tape) :
    TraceBits (R c l (e::r)) [e] (R d (f::l) r) :=
  ⟨rfl,rstep u l r⟩

lemma singleL {c d : State} {e f : Bool} (u : action c e=(f,false,d)) (l r : Tape) :
    TraceBits (L c (e::l) r) [e] (L d l (f::r)) :=
  ⟨rfl,lstep u l r⟩

lemma manyR {c : State} (u : action c false=(false,true,c)) (n : ℕ) (l r : Tape) :
    TraceBits (R c l (z n ++ r)) (z n) (R c (z n ++ l) r) := by
  induction n generalizing l with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have f := (singleR u l (z n ++ r)).next (ih (false::l))
    rw [zback] at f
    exact f

lemma manyL {c : State} (u : action c false=(false,false,c)) (n : ℕ) (l r : Tape) :
    TraceBits (L c (z n ++ l) r) (z n) (L c l (z n ++ r)) := by
  induction n generalizing r with
  | zero => exact ⟨rfl,rfl⟩
  | succ n ih =>
    have f := (singleL u (z n ++ l) r).next (ih (false::r))
    rw [zback] at f
    exact f

def pulse (i : ℕ) := z i ++ [true]
def wave (s b : ℕ) := [true] ++ (z s ++ ([true] ++ (z (b+1) ++
    ([true] ++ ([false] ++ (z b ++ ([true] ++ (z s ++ [true]))))))))

theorem wave_trace (l r : Tape) (u s a b : ℕ) :
    TraceBits (inner l r (u+1) s a (b+1)) (wave s b)
      (inner l r u (s+1) (a+1) b) := by
  unfold inner wave
  simp only [List.append_assoc,List.cons_append,List.nil_append]
  rw [ws,List.cons_append,flipL]
  apply TraceBits.next (singleR (show action .I true=(true,true,.L) from rfl) _ _)
  apply TraceBits.next (manyR (show action .L false=(false,true,.L) from rfl) s _ _)
  apply TraceBits.next (singleR (show action .L true=(true,true,.B) from rfl) _ _)
  apply TraceBits.next (manyR (show action .B false=(false,true,.B) from rfl) (b+1) _ _)
  rw [ws,List.cons_append,flipR]
  apply TraceBits.next (singleL (show action .B true=(true,false,.M) from rfl) _ _)
  rw [zs,List.cons_append]
  apply TraceBits.next (singleL (show action .M false=(true,false,.G) from rfl) _ _)
  apply TraceBits.next (manyL (show action .G false=(false,false,.G) from rfl) b _ _)
  apply TraceBits.next (singleL (show action .G true=(true,false,.H) from rfl) _ _)
  apply TraceBits.next (manyL (show action .H false=(false,false,.H) from rfl) s _ _)
  exact singleL (show action .H true=(false,false,.I) from rfl) _ _

theorem wave_form (s b : ℕ) :
    wave s b = [true] ++ pulse s ++ pulse (b+1) ++ pulse (b+1) ++ pulse s := by
  simp only [wave,pulse,List.append_assoc,List.cons_append,List.nil_append]
  rfl

lemma pulse_size (n : ℕ) : (pulse n).length=n+1 := by simp [pulse,z]

theorem wave_size (s b : ℕ) : (wave s b).length=2*s+2*b+7 := by
  rw [wave_form]
  simp only [List.length_append,pulse_size,List.length_cons,List.length_nil]
  omega

end New18.Room.Flow57
#print axioms New18.Room.Flow57.wave_trace
#print axioms New18.Room.Flow57.wave_form
