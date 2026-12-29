import OrbitDeny0
import OrbitDeny1
import OrbitDeny2
import OrbitDeny3
import OrbitDeny4
import OrbitDeny5
import OrbitDeny6
import OrbitFix
/-! Count all defined instructions in the eight possible classes.
Groups 0..3 read zero, groups 4..7 read one. -/
set_option autoImplicit false
set_option maxHeartbeats 5000000
set_option maxRecDepth 8000
namespace TM17.Next.Orbit
private theorem cases0 (a b c d : ℕ) (ha : 4≤a) (hb : 5≤b) (hc : 3≤c) (hd : 3≤d)
    (u : a+b+c+d ≤ 17) :
    (a≤6 ∧ b≤5 ∧ c≤3 ∧ d≤3) ∨
    (a≤5 ∧ b≤6 ∧ c≤3 ∧ d≤3) ∨
    (a≤5 ∧ b≤5 ∧ c≤4 ∧ d≤3) ∨
    (a≤5 ∧ b≤5 ∧ c≤3 ∧ d≤4) ∨
    (a≤4 ∧ b≤7 ∧ c≤3 ∧ d≤3) ∨
    (a≤4 ∧ b≤6 ∧ c≤4 ∧ d≤3) ∨
    (a≤4 ∧ b≤6 ∧ c≤3 ∧ d≤4) ∨
    (a≤4 ∧ b≤5 ∧ c≤5 ∧ d≤3) ∨
    (a≤4 ∧ b≤5 ∧ c≤4 ∧ d≤4) ∨
    (a≤4 ∧ b≤5 ∧ c≤3 ∧ d≤5) := by
  by_cases l06 : 6≤a
  · exact (Or.inl ⟨by omega,by omega,by omega,by omega⟩)
  by_cases l05 : 5≤a
  · by_cases l16 : 6≤b
    · exact (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
    by_cases l24 : 4≤c
    · exact (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))
    exact (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))))
  by_cases l17 : 7≤b
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))))
  by_cases l16 : 6≤b
  · by_cases l24 : 4≤c
    · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))))))
    exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))))))
  by_cases l25 : 5≤c
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))))))))
  by_cases l24 : 4≤c
  · exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))))))))
  exact (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩)))))))))

private theorem cases1 (a b c d : ℕ) (ha : 3≤a) (hb : 2≤b) (hc : 4≤c) (hd : 7≤d)
    (u : a+b+c+d ≤ 17) :
    (a≤4 ∧ b≤2 ∧ c≤4 ∧ d≤7) ∨
    (a≤3 ∧ b≤3 ∧ c≤4 ∧ d≤7) ∨
    (a≤3 ∧ b≤2 ∧ c≤5 ∧ d≤7) ∨
    (a≤3 ∧ b≤2 ∧ c≤4 ∧ d≤8) := by
  by_cases l04 : 4≤a
  · exact (Or.inl ⟨by omega,by omega,by omega,by omega⟩)
  by_cases l13 : 3≤b
  · exact (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩))
  by_cases l25 : 5≤c
  · exact (Or.inr (Or.inr (Or.inl ⟨by omega,by omega,by omega,by omega⟩)))
  exact (Or.inr (Or.inr (Or.inr ⟨by omega,by omega,by omega,by omega⟩)))


variable {k : ℕ} {M : Machine k} {q : ℕ → Fin k}

def Counts (M : Machine k) :=
  size M 0 ≤ 4 ∧ size M 1 ≤ 7 ∧ size M 2 ≤ 3 ∧ size M 3 ≤ 3 ∧
  size M 4 ≤ 3 ∧ size M 5 ≤ 2 ∧ size M 6 ≤ 5 ∧ size M 7 ≤ 7

theorem counts (h : Atlas M q chart) (le : k≤17) : Counts M := by
  have z7 : 7 ≤ size M 7 := by
    by_contra bad
    exact deny00000006 h (by omega)
  have a := cases0 _ _ _ _ (lb0 h) (lb1 h) (lb2 h) (lb3 h) ((cap (b:=0) (.inl rfl) M).trans le)
  have b := cases1 _ _ _ _ (lb4 h) (lb5 h) (lb6 h) z7 ((cap (b:=4) (.inr rfl) M).trans le)
  rcases a with ⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩|⟨h0,h1,h2,h3⟩
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny05304247 h h1 h2 h4 h5 h6 h7)
    · exact False.elim (deny05003047 h h1 h4 h6 h7)
    · exact False.elim (deny05033207 h h1 h3 h4 h5 h7)
    · exact False.elim (deny05303240 h h1 h2 h4 h5 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny56334247 h h0 h1 h2 h3 h4 h5 h6 h7)
    · exact False.elim (deny06333040 h h1 h2 h3 h4 h6)
    · exact False.elim (deny06333257 h h1 h2 h3 h4 h5 h6 h7)
    · exact False.elim (deny06333040 h h1 h2 h3 h4 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny55030247 h h0 h1 h3 h5 h6 h7)
    · exact False.elim (deny05003047 h h1 h4 h6 h7)
    · exact False.elim (deny05033207 h h1 h3 h4 h5 h7)
    · exact False.elim (deny05033240 h h1 h3 h4 h5 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny05304247 h h1 h2 h4 h5 h6 h7)
    · exact False.elim (deny05003047 h h1 h4 h6 h7)
    · exact False.elim (deny05343207 h h1 h2 h3 h4 h5 h7)
    · exact False.elim (deny05303240 h h1 h2 h4 h5 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny40030247 h h0 h3 h5 h6 h7)
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
    · exact ⟨h0,h1,h2,h3,h4,h5,h6,h7⟩
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny40030247 h h0 h3 h5 h6 h7)
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
    · exact False.elim (deny46033207 h h0 h1 h3 h4 h5 h7)
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny40300247 h h0 h2 h5 h6 h7)
    · exact False.elim (deny40303048 h h0 h2 h4 h6 (le_trans h7 (by decide)))
    · exact False.elim (deny46343257 h h0 h1 h2 h3 h4 h5 h6 h7)
    · exact False.elim (deny40303048 h h0 h2 h4 h6 h7)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny40030247 h h0 h3 h5 h6 h7)
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
    · exact False.elim (deny45043207 h h0 h1 (le_trans h3 (by decide)) h4 h5 h7)
    · exact False.elim (deny40033040 h h0 h3 h4 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny45000247 h h0 h1 h5 h6 h7)
    · exact False.elim (deny05003047 h h1 h4 h6 h7)
    · exact False.elim (deny45043207 h h0 h1 h3 h4 h5 h7)
    · exact False.elim (deny45043240 h h0 h1 h3 h4 h5 h6)
  · rcases b with ⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩|⟨h4,h5,h6,h7⟩
    · exact False.elim (deny40300247 h h0 h2 h5 h6 h7)
    · exact False.elim (deny05003047 h h1 h4 h6 h7)
    · exact False.elim (deny45303207 h h0 h1 h2 h4 h5 h7)
    · exact False.elim (deny05303240 h h1 h2 h4 h5 h6)

theorem wiring (h : Atlas M q chart) (le : k≤17) : Wires q := by
  obtain ⟨a,b,c,d,e,f,g,i⟩ := counts h le
  exact fix h a b c d e f g i

end TM17.Next.Orbit
#print axioms TM17.Next.Orbit.counts
#print axioms TM17.Next.Orbit.wiring
