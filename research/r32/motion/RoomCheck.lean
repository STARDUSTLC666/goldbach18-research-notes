import HeadFirst
/-! Explore an initially unknown tape as needed. Only first visits
to fresh cells branch. The stored lists contain exactly the known
part on each side, nearest cell first. -/
set_option autoImplicit false
set_option maxHeartbeats 3200000
set_option maxRecDepth 16000
namespace New18.Room

def hit : State → Bool → Bool → Bool
  | .M, true, false => true
  | .F, false, true => true
  | _, _, _ => false

def extend (side : Tape) (q : ℕ) (f : Bool → Tape → ℕ → Bool) : Bool :=
  match side with
  | b::r => f b r q
  | [] => match q with
    | 0 => false
    | k+1 => f false [] k || f true [] k

def possible : ℕ → ℕ → State → Tape → Bool → Tape → Bool
  | 0, _, _, _, _, _ => true
  | n+1, q, s, l, h, r =>
    let v := action s h
    if v.2.1 then
      extend r q fun b rs u =>
        !(hit s h b) && possible n u v.2.2 (v.1::l) b rs
    else
      extend l q fun b ls u =>
        !(hit s h b) && possible n u v.2.2 ls b (v.1::r)

def bound (q n : ℕ) (s : State) : Bool :=
  !(possible (n+1) q s [] false [] || possible (n+1) q s [] true [])

end New18.Room
