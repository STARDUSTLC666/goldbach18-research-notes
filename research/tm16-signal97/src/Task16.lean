import Maximum
/-! Link to the official time inequality. The only numerical input
is a finite prime-pair certificate through 412 inclusive. -/
set_option autoImplicit false
set_option maxHeartbeats 23000000
set_option maxRecDepth 16000
namespace TM17.Bound16


def Bad (n : ℕ) := 4≤n ∧ Even n ∧ ∀ p q : ℕ, p.Prime → q.Prime → p+q≠n

def Timing (m : Machine 16) (s : Fin 16) :=
  ∀ t, haltAt m (blank s) t → ∃ n, Bad n ∧ n≤2*t+4

def Correct (m : Machine 16) (s : Fin 16) :=
  ((∃ t, haltAt m (blank s) t) ↔ ∃ n, Bad n) ∧ Timing m s

def PublicGoal : Prop := by
  exact (
    let Config := Fin 16 × (ℤ → Bool)
    let Move := Bool × Bool × Fin 16
    let Row := Option Move × Option Move
    let bad := fun (n : ℕ) =>
      4 ≤ n ∧ Even n ∧
        ∀ p q : ℕ, Nat.Prime p → Nat.Prime q → p + q ≠ n
    ∃ M : Fin 16 → Row,
      let step := fun (c : Config) =>
        let row := M c.1
        ((if c.2 0 then row.2 else row.1)).map fun (bit, right, q) =>
          let displacement : ℤ := if right then 1 else -1
          (q, fun i =>
            let j := i + displacement
            if j = 0 then bit else c.2 j)
      let initial : Config := (0, fun _ => false)
      let run := fun (t : ℕ) =>
        Nat.rec (motive := fun _ => Option Config) (some initial)
          (fun _ previous => previous.bind step) t
      let haltAt := fun (t : ℕ) =>
        ∃ c : Config, run t = some c ∧ step c = none
      ((∃ t : ℕ, haltAt t) ↔ (∃ n : ℕ, bad n)) ∧
      (∀ t : ℕ, haltAt t → ∃ n : ℕ, bad n ∧ n ≤ 2 * t + 4)
  )

theorem sameGoal : PublicGoal ↔ ∃ m : Machine 16, Correct m 0 := Iff.rfl

def small (i : ℕ) := (582611750625922052468128602504618651159287273845287957260032989918338947004179442801218481699072123296760482454681237142441988268610238662055853267005920712160261447340688481415978972557003057795592719580276672322362316404837925086062564563953014146932412294085066093104722124460810118593850671239599953779809666094973764542480481476797997782431445801139671532202969265900893340695553149098737018865157416016653084735096526791129867687700562038119105557340624016773294582576783113279110316802 >>> (8*i))%256

def checked (n : ℕ) :=
  decide (2≤n ∧ n≤412) &&
    (List.range 19).all (fun i => decide (n < (i+2)*(i+2)) || n%(i+2) != 0)

theorem checkedPrime {n : ℕ} (h : checked n=true) : n.Prime := by
  rw [checked,Bool.and_eq_true,decide_eq_true_eq,List.all_eq_true] at h
  refine Nat.prime_def_le_sqrt.mpr ⟨h.1.1,?_⟩
  intro m hm le d
  have b : n.sqrt < 21 := Nat.sqrt_lt.mpr (by omega)
  have a := h.2 (m-2) (List.mem_range.mpr (by omega))
  rw [Nat.sub_add_cancel hm, Nat.mod_eq_zero_of_dvd d] at a
  have sq := Nat.le_sqrt.mp le
  simp [show ¬n < m*m by omega] at a

theorem tableOK : ∀ i : Fin 205,
    let n := 2*i.val+4
    checked (small i.val)=true ∧ checked (n-small i.val)=true ∧ small i.val≤n := by
  decide +kernel

theorem pairs (i : Fin 205) :
    let n := 2*i.val+4
    (small i.val).Prime ∧ (n-small i.val).Prime ∧ small i.val≤n := by
  obtain ⟨p,q,l⟩ := tableOK i
  exact ⟨checkedPrime p,checkedPrime q,l⟩

theorem finite {n : ℕ} (le : n≤412) : ¬Bad n := by
  rintro ⟨lo,⟨a,e⟩,bad⟩
  let i := (n-4)/2
  have w := pairs ⟨i, by unfold i; omega⟩
  change (small i).Prime ∧ (2*i+4-small i).Prime ∧ small i≤2*i+4 at w
  exact bad _ _ w.1 w.2.1 (by unfold i at *;omega)

theorem reject {m : Machine 16} (a : Agrees m 204) (hole : Missing m) :
    ¬ Timing m 0 := by
  intro h
  obtain ⟨n,b,le⟩ := h 204 (stop204 (agreesIff.mp a) hole)
  exact finite le b

theorem necessary {m : Machine 16} (a : Agrees m 204) (g : Correct m 0) :
    ¬∃ n, Bad n := by
  intro b
  obtain ⟨_,f⟩ := g.1.mpr b
  exact reject a (hasHole f) g.2

theorem never {t : ℕ} : ¬haltAt quotient16 (blank 0) t :=
  fun f => complete (hasHole f)

theorem restrictedIff :
    (∃ m : Machine 16, Agrees m 204 ∧ Correct m 0) ↔
      ∀ n : ℕ, 4≤n → Even n → ∃ p q : ℕ, p.Prime ∧ q.Prime ∧ p+q=n := by
  constructor
  · rintro ⟨m,a,g⟩ n l even
    by_contra! bad
    exact necessary a g ⟨n,l,even,bad⟩
  intro h
  refine ⟨quotient16,agreesIff.mpr liveMoves,?_,?_⟩
  · refine iff_of_false (by rintro ⟨_,g⟩;exact never g) ?_
    rintro ⟨n,l,e,b⟩
    obtain ⟨p,q,a,c,f⟩ := h n l e
    exact b p q a c f
  exact fun _ g => (never g).elim

end TM17.Bound16
#print axioms TM17.Bound16.sameGoal
#print axioms TM17.Bound16.reject
#print axioms TM17.Bound16.restrictedIff
