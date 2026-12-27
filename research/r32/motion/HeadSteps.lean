import HeadSweep
set_option autoImplicit false
set_option maxHeartbeats 2600000
set_option maxRecDepth 16000
namespace New18.Head
open Motion
theorem A0 (l r : Tape) : Box (R .A l (false::r)) (R .A (true::l) r) 1 1 0 1 := right (right1 (show action .A false = (true,true,.A) from rfl) _ _)
theorem As (n : ℕ) (l r : Tape) : Box (R .A l (z n ++ r)) (R .A (w n ++ l) r) n n 0 n := right (rights (show action .A false = (true,true,.A) from rfl) n _ _)
theorem A1 (l r : Tape) : Box (R .A l (true::r)) (R .K (true::l) r) 1 1 0 1 := right (right1 (show action .A true = (true,true,.K) from rfl) _ _)
theorem B0 (l r : Tape) : Box (R .B l (false::r)) (R .B (false::l) r) 1 1 0 1 := right (right1 (show action .B false = (false,true,.B) from rfl) _ _)
theorem Bs (n : ℕ) (l r : Tape) : Box (R .B l (z n ++ r)) (R .B (z n ++ l) r) n n 0 n := right (rights (show action .B false = (false,true,.B) from rfl) n _ _)
theorem B1 (l r : Tape) : Box (L .B (true::l) r) (L .M l (true::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .B true = (true,false,.M) from rfl) _ _)
theorem F0 (l r : Tape) : Box (L .F (false::l) r) (L .M l (false::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .F false = (false,false,.M) from rfl) _ _)
theorem F1 (l r : Tape) : Box (R .F l (true::r)) (R .F (false::l) r) 1 1 0 1 := right (right1 (show action .F true = (false,true,.F) from rfl) _ _)
theorem Fs (n : ℕ) (l r : Tape) : Box (R .F l (w n ++ r)) (R .F (z n ++ l) r) n n 0 n := right (rights (show action .F true = (false,true,.F) from rfl) n _ _)
theorem G0 (l r : Tape) : Box (L .G (false::l) r) (L .G l (false::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .G false = (false,false,.G) from rfl) _ _)
theorem Gs (n : ℕ) (l r : Tape) : Box (L .G (z n ++ l) r) (L .G l (z n ++ r)) n (-(n:ℤ)) (-(n:ℤ)) 0 := left (lefts (show action .G false = (false,false,.G) from rfl) n _ _)
theorem G1 (l r : Tape) : Box (L .G (true::l) r) (L .H l (true::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .G true = (true,false,.H) from rfl) _ _)
theorem H0 (l r : Tape) : Box (L .H (false::l) r) (L .H l (false::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .H false = (false,false,.H) from rfl) _ _)
theorem Hs (n : ℕ) (l r : Tape) : Box (L .H (z n ++ l) r) (L .H l (z n ++ r)) n (-(n:ℤ)) (-(n:ℤ)) 0 := left (lefts (show action .H false = (false,false,.H) from rfl) n _ _)
theorem H1 (l r : Tape) : Box (L .H (true::l) r) (L .I l (false::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .H true = (false,false,.I) from rfl) _ _)
theorem I0 (l r : Tape) : Box (R .I l (false::r)) (R .A (false::l) r) 1 1 0 1 := right (right1 (show action .I false = (false,true,.A) from rfl) _ _)
theorem I1 (l r : Tape) : Box (R .I l (true::r)) (R .L (true::l) r) 1 1 0 1 := right (right1 (show action .I true = (true,true,.L) from rfl) _ _)
theorem K0 (l r : Tape) : Box (R .K l (false::r)) (R .N (true::l) r) 1 1 0 1 := right (right1 (show action .K false = (true,true,.N) from rfl) _ _)
theorem K1 (l r : Tape) : Box (R .K l (true::r)) (R .D (true::l) r) 1 1 0 1 := right (right1 (show action .K true = (true,true,.D) from rfl) _ _)
theorem L0 (l r : Tape) : Box (R .L l (false::r)) (R .L (false::l) r) 1 1 0 1 := right (right1 (show action .L false = (false,true,.L) from rfl) _ _)
theorem Ls (n : ℕ) (l r : Tape) : Box (R .L l (z n ++ r)) (R .L (z n ++ l) r) n n 0 n := right (rights (show action .L false = (false,true,.L) from rfl) n _ _)
theorem L1 (l r : Tape) : Box (R .L l (true::r)) (R .B (true::l) r) 1 1 0 1 := right (right1 (show action .L true = (true,true,.B) from rfl) _ _)
theorem M0 (l r : Tape) : Box (L .M (false::l) r) (L .G l (true::r)) 1 (-(1:ℤ)) (-(1:ℤ)) 0 := left (left1 (show action .M false = (true,false,.G) from rfl) _ _)
theorem M1 (l r : Tape) : Box (R .M l (true::r)) (R .F (true::l) r) 1 1 0 1 := right (right1 (show action .M true = (true,true,.F) from rfl) _ _)
theorem N0 (l r : Tape) : Box (R .N l (false::r)) (R .N (false::l) r) 1 1 0 1 := right (right1 (show action .N false = (false,true,.N) from rfl) _ _)
theorem Ns (n : ℕ) (l r : Tape) : Box (R .N l (z n ++ r)) (R .N (z n ++ l) r) n n 0 n := right (rights (show action .N false = (false,true,.N) from rfl) n _ _)
theorem N1 (l r : Tape) : Box (R .N l (true::r)) (R .F (false::l) r) 1 1 0 1 := right (right1 (show action .N true = (false,true,.F) from rfl) _ _)
end New18.Head
