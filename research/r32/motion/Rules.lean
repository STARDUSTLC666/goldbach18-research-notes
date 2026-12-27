import Paths
namespace New18
set_option autoImplicit false
theorem A0 (l r : Tape) : Track (R .A l (false::r)) (R .A (true::l) r) 1 := rt (by decide) rfl _ _
theorem As (n : ℕ) (l r : Tape) : Track (R .A l (z n ++ r)) (R .A (w n ++ l) r) n :=
  rs (by decide : State.A ≠ .O) (show action .A false = (true,true,.A) from rfl) n _ _
theorem A1 (l r : Tape) : Track (R .A l (true::r)) (R .K (true::l) r) 1 := rt (by decide) rfl _ _
theorem B0 (l r : Tape) : Track (R .B l (false::r)) (R .B (false::l) r) 1 := rt (by decide) rfl _ _
theorem Bs (n : ℕ) (l r : Tape) : Track (R .B l (z n ++ r)) (R .B (z n ++ l) r) n :=
  rs (by decide : State.B ≠ .O) (show action .B false = (false,true,.B) from rfl) n _ _
theorem B1 (l r : Tape) : Track (L .B (true::l) r) (L .M l (true::r)) 1 := lt (by decide) rfl _ _
theorem F0 (l r : Tape) : Track (L .F (false::l) r) (L .M l (false::r)) 1 := lt (by decide) rfl _ _
theorem F1 (l r : Tape) : Track (R .F l (true::r)) (R .F (false::l) r) 1 := rt (by decide) rfl _ _
theorem Fs (n : ℕ) (l r : Tape) : Track (R .F l (w n ++ r)) (R .F (z n ++ l) r) n :=
  rs (by decide : State.F ≠ .O) (show action .F true = (false,true,.F) from rfl) n _ _
theorem G0 (l r : Tape) : Track (L .G (false::l) r) (L .G l (false::r)) 1 := lt (by decide) rfl _ _
theorem Gs (n : ℕ) (l r : Tape) : Track (L .G (z n ++ l) r) (L .G l (z n ++ r)) n :=
  ls (by decide : State.G ≠ .O) (show action .G false = (false,false,.G) from rfl) n _ _
theorem G1 (l r : Tape) : Track (L .G (true::l) r) (L .H l (true::r)) 1 := lt (by decide) rfl _ _
theorem H0 (l r : Tape) : Track (L .H (false::l) r) (L .H l (false::r)) 1 := lt (by decide) rfl _ _
theorem Hs (n : ℕ) (l r : Tape) : Track (L .H (z n ++ l) r) (L .H l (z n ++ r)) n :=
  ls (by decide : State.H ≠ .O) (show action .H false = (false,false,.H) from rfl) n _ _
theorem H1 (l r : Tape) : Track (L .H (true::l) r) (L .I l (false::r)) 1 := lt (by decide) rfl _ _
theorem I0 (l r : Tape) : Track (R .I l (false::r)) (R .A (false::l) r) 1 := rt (by decide) rfl _ _
theorem I1 (l r : Tape) : Track (R .I l (true::r)) (R .L (true::l) r) 1 := rt (by decide) rfl _ _
theorem K0 (l r : Tape) : Track (R .K l (false::r)) (R .N (true::l) r) 1 := rt (by decide) rfl _ _
theorem K1 (l r : Tape) : Track (R .K l (true::r)) (R .D (true::l) r) 1 := rt (by decide) rfl _ _
theorem L0 (l r : Tape) : Track (R .L l (false::r)) (R .L (false::l) r) 1 := rt (by decide) rfl _ _
theorem Ls (n : ℕ) (l r : Tape) : Track (R .L l (z n ++ r)) (R .L (z n ++ l) r) n :=
  rs (by decide : State.L ≠ .O) (show action .L false = (false,true,.L) from rfl) n _ _
theorem L1 (l r : Tape) : Track (R .L l (true::r)) (R .B (true::l) r) 1 := rt (by decide) rfl _ _
theorem M0 (l r : Tape) : Track (L .M (false::l) r) (L .G l (true::r)) 1 := lt (by decide) rfl _ _
theorem M1 (l r : Tape) : Track (R .M l (true::r)) (R .F (true::l) r) 1 := rt (by decide) rfl _ _
theorem N0 (l r : Tape) : Track (R .N l (false::r)) (R .N (false::l) r) 1 := rt (by decide) rfl _ _
theorem Ns (n : ℕ) (l r : Tape) : Track (R .N l (z n ++ r)) (R .N (z n ++ l) r) n :=
  rs (by decide : State.N ≠ .O) (show action .N false = (false,true,.N) from rfl) n _ _
theorem N1 (l r : Tape) : Track (R .N l (true::r)) (R .F (false::l) r) 1 := rt (by decide) rfl _ _
end New18
