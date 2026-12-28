import RecoverFront
/-! Arithmetic scope of the certified 17-state row routine. -/
set_option autoImplicit false
namespace TM17.Recover
variable (q0 : Slot) (l r : Bits) {n a b : ℕ}

def SplitExists (s : ℕ) : Prop := ∃ i j : ℕ, i.Prime ∧ j.Prime ∧ i+j=s

theorem four : SolvedRow q0 l r 4 :=
  ⟨2,2,by decide,by decide,rfl,Run1.ofGo (by omega)
    (win q0 (p:=2) (u:=2) (k:=0) (by decide) (by decide) (by decide) l r)⟩

theorem genuine (success : SolvedRow q0 l r n) : SplitExists n := by
  obtain ⟨p,q,pa,pb,e,_⟩ := success
  exact ⟨p,q,pa,pb,e⟩

theorem missedSummands (even : n%2=0) (miss : ¬SolvedRow q0 l r n)
    (pa : a.Prime) (pb : b.Prime) (eq : a+b=n) :
    11≤a ∧ 11≤b ∧ (a+2).Prime ∧ (b+2).Prime := by
  subst n
  have qa := pa.two_le
  have qb := pb.two_le
  have ha := pa.eq_two_or_odd
  have hb := pb.eq_two_or_odd
  have ne : a+b≠4 := fun e => miss (e.symm ▸ four q0 l r)
  have ab : ¬(b<11 ∨ ¬(a+2).Prime) :=
    fun h => miss (covered q0 l r pa pb (by omega) even h)
  have ba : ¬(a<11 ∨ ¬(b+2).Prime) := by
    intro h
    apply miss
    rw [Nat.add_comm]
    exact covered q0 l r pb pa (by omega) (by omega) h
  exact ⟨le_of_not_gt (fun h => ba (.inl h)),le_of_not_gt (fun h => ab (.inl h)),
    Classical.byContradiction fun h => ab (.inr h),Classical.byContradiction fun h => ba (.inr h)⟩

theorem twinResidue (lo : 11≤a) (pa : a.Prime) (ta : (a+2).Prime) : a%6=5 := by
  have odd := pa.eq_two_or_odd
  have x := (Nat.prime_def_lt'.mp pa).2 3 (by decide) (by omega)
  have y := (Nat.prime_def_lt'.mp ta).2 3 (by decide) (by omega)
  have c : a%6=1 ∨ a%6=3 ∨ a%6=5 := by omega
  rcases c with h|h|h
  · exfalso;apply y;exact ⟨2*(a/6)+1,by omega⟩
  · exfalso;apply x;exact ⟨2*(a/6)+1,by omega⟩
  · exact h

theorem obstruction (even : n%2=0) (has : SplitExists n) (miss : ¬SolvedRow q0 l r n) :
    n%6=4 ∧ ∀ i j : ℕ, i.Prime → j.Prime → i+j=n →
      11≤i ∧ 11≤j ∧ (i+2).Prime ∧ (j+2).Prime := by
  obtain ⟨a,b,pa,pb,eq⟩ := has
  obtain ⟨la,lb,ta,tb⟩ := missedSummands q0 l r even miss pa pb eq
  have x := twinResidue la pa ta
  have y := twinResidue lb pb tb
  exact ⟨by omega,fun _ _ => missedSummands q0 l r even miss⟩

theorem twoClasses (even : n%2=0) (allowed : n%6≠4) :
    SolvedRow q0 l r n ↔ SplitExists n := by
  refine ⟨genuine q0 l r,fun has => ?_⟩
  by_contra miss
  exact allowed (obstruction q0 l r even has miss).1

end TM17.Recover
#print axioms TM17.Recover.four
#print axioms TM17.Recover.obstruction
#print axioms TM17.Recover.twoClasses

