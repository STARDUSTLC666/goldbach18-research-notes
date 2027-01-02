import Delay107
import Physical107
/-! Exact inference and the first possible departure from the blank
action stream, with no state numbering or totality assumption. -/
set_option autoImplicit false
set_option maxHeartbeats 24000000
namespace Shape107
open ZeroStart QuickStream

def agreesTo (m : Table) (s : S) (k : ℕ) :=
  ∀ i, i<k → obsAt m s i=some (emit 0 i)
def forever (m : Table) (s : S) := ∀ i, obsAt m s i=some (emit 0 i)
def breaks (m : Table) (s : S) (k : ℕ) :=
  agreesTo m s k ∧ obsAt m s k≠some (emit 0 k)

theorem view {m : Table} {s : S} {k : ℕ} (h : k≤231) :
    agreesTo m s k ↔ plays m s k := by
  have r := (physical (model 0) 0 231).mp
    ((prefix231 _ _).mpr ⟨0,own 0⟩)
  have a (i : ℕ) (l : i<k) : some (emit 0 i)=some (ink (16+i),right (16+i)) :=
    (transported (v:=0) (own 0) i).symm.trans (r i (by omega))
  rw [physical]
  exact ⟨fun g i l => (g i l).trans (a i l),fun g i l => (g i l).trans (a i l).symm⟩

theorem complete230 (m : Table) (s : S) :
    agreesTo m s 230 ↔ ∃! v : Fin 9, Same m s v := (view (by decide)).trans (nine m s)
theorem complete231 (m : Table) (s : S) :
    agreesTo m s 231 ↔ ∃! v : V, Same m s v := (view (by decide)).trans (eight m s)

theorem first230 : breaks (model 8) 0 230 := by
  have a : agreesTo (model 8) 0 230 := (view (by decide)).mpr sharp.1
  refine ⟨a,fun e => sharp.2 ((view (by decide)).mp ?_)⟩
  intro i l
  by_cases g : i=230
  · subst i;exact e
  exact a i (by omega)

theorem agreement {m u : Table} {s z : S} {v w : V}
    (a : Same m s v) (b : Same u z w) :
    (∀ i, obsAt m s i=obsAt u z i) ↔ (tag v=tag w ∨ GB) := by
  rw [←classes]
  constructor
  · intro h i
    exact Option.some.inj (((transported a i).symm.trans (h i)).trans (transported b i))
  · intro h i
    rw [transported a,transported b,h]

theorem allTime (m : Table) (s : S) :
    forever m s ↔ Same m s 0 ∨ (agreesTo m s 231 ∧ GB) := by
  constructor
  · intro h
    have a : agreesTo m s 231 := fun i _ => h i
    obtain ⟨v,e,_⟩ := (complete231 _ _).mp a
    by_cases ne : v=0
    · subst v;exact Or.inl e
    have b : AllAgree 0 v := fun i => Option.some.inj ((h i).symm.trans (transported e i))
    exact Or.inr ⟨a,(compareZero v ne).mp b⟩
  · rintro (h|⟨h,g⟩)
    · exact transported (v:=0) h
    obtain ⟨v,a,_⟩ := (complete231 _ _).mp h
    exact fun i => (transported a i).trans (congrArg some ((allIf g v) i).symm)

theorem lowerCount (t : ℕ) (f : Before t) (p : alarm (trace t)) :
    ∃ n, BadEven n ∧ (∀ d, BadEven d → n≤d) ∧ trace t=output n ∧
      (n+1)^2+301≤2*t := by
  obtain ⟨n,b,e,clock⟩ := decode p
  refine ⟨n,b,?_,e,clock⟩
  intro d h
  obtain ⟨u,z⟩ := complete h
  by_contra! lt
  have l := (order h.1 b.1 z e).mpr lt
  exact f u l (by rw [z];exact outputAlarm _)

theorem departure {m : Table} {s : S} {v : V} (a : Same m s v)
    (ne : v≠0) {t : ℕ} (f : Before t) (p : alarm (trace t)) :
    breaks m s (if v=1 then t+1 else t) := by
  have agree (i : ℕ) (l : i<t) :=
    (transported a i).trans (congrArg some ((sameBefore v _ f).2 i l).symm)
  by_cases g : v=1
  · subst v
    rw [ite_eq_left rfl]
    refine ⟨?_,?_⟩
    · intro i l
      by_cases e : i=t
      · subst i;rw [transported (v:=1) a,(changed f p).1,(pulse p).1]
      exact agree _ (by omega)
    · rw [transported (v:=1) a,(changed f p).2,(pulse p).2.1];decide
  rw [ite_eq_right g]
  have n0 : v.val≠0 := fun e => ne (Fin.ext e)
  have n1 : v.val≠1 := fun e => g (Fin.ext e)
  refine ⟨agree,?_⟩
  rw [transported a,(originA (by omega) (untilReport v _ f) p).2.1,(pulse p).1];decide

theorem dichotomy (g : ¬GB) :
    ∃ n t, BadEven n ∧ (∀ d, BadEven d → n≤d) ∧ trace t=output n ∧
      (n+1)^2+301≤2*t ∧ ∀ m s, agreesTo m s 231 →
        forever m s ∨ breaks m s t ∨ breaks m s (t+1) := by
  obtain ⟨t,f,p⟩ := first g
  obtain ⟨n,b,h,r,c⟩ := lowerCount _ f p
  refine ⟨n,t,b,h,r,c,?_⟩
  intro m s a
  obtain ⟨v,e,_⟩ := (complete231 _ _).mp a
  by_cases ne : v=0
  · subst v;exact .inl (transported (v:=0) e)
  have u := departure e ne f p
  split at u
  · exact .inr (.inr u)
  · exact .inr (.inl u)

theorem extendsIff : (∀ m s, agreesTo m s 231 → forever m s) ↔ GB := by
  constructor
  · intro h
    have g := h (model 2) 0 ((complete231 _ _).mpr
      ((eight _ _).mp ((prefix231 _ _).mpr ⟨2,own 2⟩)))
    exact (compareZero 2 (by decide)).mp
      (fun i => Option.some.inj ((g i).symm.trans (transported (v:=2) (own 2) i)))
  · exact fun g _ _ h => (allTime _ _).mpr (.inr ⟨h,g⟩)
end Shape107
#print axioms Shape107.complete230
#print axioms Shape107.complete231
#print axioms Shape107.first230
#print axioms Shape107.agreement
#print axioms Shape107.allTime
#print axioms Shape107.dichotomy
#print axioms Shape107.extendsIff
