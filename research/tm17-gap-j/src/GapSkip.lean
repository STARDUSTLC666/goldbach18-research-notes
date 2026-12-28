import GapReset
/-!
Modified from skayla2007's submission, developed with OpenAI Codex,
in CGandGameEngineLearner/goldbach-proofs (Apache-2.0), revision
72da4dbca55f66fa6244700cfb5bf848726a9e13. See NOTICE for the earlier
skayla2007 and Google DeepMind Cryptids work. This 17-state local
controller uses a split right word and leaves J0 free. It is a partial
construction. No self-start or correct merge is claimed.
-/
/-!
# Resume at a row with right argument 2 after at most two skips

The arithmetic lemmas describe precisely which skipped rows are certified
by elementary prime witnesses. No general Goldbach result is inferred.
-/
set_option autoImplicit false
set_option maxHeartbeats 2300000
namespace TM17.Gap
variable {p q s z : ℕ}

def Jump (s z : ℕ) : Prop :=
  z≤2 ∧ (∀ i : ℕ, i<z → (s+2*i+1).Prime) ∧ ¬(s+2*z+1).Prime

theorem noTriple (hs : 4≤s) (h : (s+1).Prime) (g : (s+3).Prime) :
    ¬(s+5).Prime := by
  intro f
  have a := (Nat.prime_def_lt'.mp h).2 3 (by decide) (by omega)
  have b := (Nat.prime_def_lt'.mp g).2 3 (by decide) (by omega)
  have c := (Nat.prime_def_lt'.mp f).2 3 (by decide) (by omega)
  omega

theorem basic (hs : 4≤s) (h : ¬(s+1).Prime) :
    reaches program (Long.pair (s+1) 1) (Long.pair s 2) :=
  ⟨_,by unfold leftTime;omega,left (by omega : 2≤s+1) h 1⟩

theorem onward (hs : 4≤s) :
    ∃ z : ℕ, Jump s z ∧ reaches program (Long.pair (s+1) 1) (Long.pair (s+2*z) 2) := by
  by_cases a : (s+1).Prime
  · have pa : reaches program (Long.pair (s+1) 1) (Long.pair (s+3) 1) :=
      ⟨_,by unfold bumpTime;omega,bump a⟩
    by_cases b : (s+3).Prime
    · have pb : reaches program (Long.pair (s+3) 1) (Long.pair (s+5) 1) :=
        ⟨_,by unfold bumpTime;omega,bump b⟩
      have c := noTriple hs a b
      refine ⟨2,⟨by decide,?_,c⟩,pa.trans (pb.trans (basic (by omega : 4≤s+4) c))⟩
      intro i hi
      obtain rfl|rfl : i=0 ∨ i=1 := by omega
      · exact a
      · exact b
    · refine ⟨1,⟨by decide,?_,b⟩,pa.trans (basic (by omega : 4≤s+2) b)⟩
      intro i hi
      obtain rfl : i=0 := by omega
      exact a
  · exact ⟨0,⟨by decide,by intros;omega,a⟩,basic hs a⟩

theorem nextRow (hp : p.Prime) (hq : q.Prime) :
    ∃ z : ℕ, Jump (p+q) z ∧ reaches program (Long.pair p q) (Long.pair (p+q+2*z) 2) := by
  have x := hp.two_le
  have y := hq.two_le
  obtain ⟨z,h,path⟩ := onward (by omega : 4≤p+q)
  have start : reaches program (Long.pair p q) (Long.pair (p+q+1) 1) :=
    ⟨_,by unfold joinTime;omega,join hp hq⟩
  exact ⟨z,h,start.trans path⟩

theorem correctMerge (hp : p.Prime) (hq : q.Prime) (h : ¬(p+q+1).Prime) :
    reaches program (Long.pair p q) (Long.pair (p+q) 2) := by
  have x := hp.two_le
  have y := hq.two_le
  have start : reaches program (Long.pair p q) (Long.pair (p+q+1) 1) :=
    ⟨_,by unfold joinTime;omega,join hp hq⟩
  exact start.trans (basic (by omega) h)

def Represented (s : ℕ) : Prop := ∃ a b : ℕ, a.Prime ∧ b.Prime ∧ a+b=s

theorem secondSkip (jump : Jump s z) (h : 2≤z) : Represented (s+4) :=
  ⟨s+1,3,jump.2.1 0 (by omega),by decide,by omega⟩

theorem firstSmall (hp : p.Prime) (hq : q.Prime) (small : q≤5)
    (jump : Jump (p+q) z) (h : 1≤z) : Represented (p+q+2) := by
  have p2 := hp.two_le
  have q2 := hq.two_le
  obtain rfl|rfl|rfl|rfl : q=2 ∨ q=3 ∨ q=4 ∨ q=5 := by omega
  · have prime : (p+3).Prime := jump.2.1 0 h
    have x := hp.eq_two_or_odd
    have y := prime.eq_two_or_odd
    obtain rfl : p=2 := by omega
    exact ⟨3,3,by decide,by decide,rfl⟩
  · exact ⟨p,5,hp,by decide,rfl⟩
  · exact (show ¬Nat.Prime 4 by decide).elim hq
  · exact ⟨p,7,hp,by decide,rfl⟩

/-- For a witness containing 2, 3 or 5, even a jump of two leaves
no unchecked value strictly before the resumed target sum. -/
theorem smallWitness (hp : p.Prime) (hq : q.Prime) (small : min p q≤5) :
    ∃ z : ℕ, Jump (p+q) z ∧
      reaches program (Long.pair p q) (Long.pair (p+q+2*z) 2) ∧
      ∀ i : ℕ, i≤z → Represented (p+q+2*i) := by
  obtain ⟨k,h,path⟩ := nextRow hp hq
  refine ⟨k,h,path,?_⟩
  intro i hi
  have bound := h.1
  obtain rfl|rfl|rfl : i=0 ∨ i=1 ∨ i=2 := by omega
  · exact ⟨p,q,hp,hq,rfl⟩
  · by_cases low : q≤5
    · exact firstSmall hp hq low h hi
    · rw [Nat.add_comm p q] at h ⊢
      exact firstSmall hq hp (by omega) h hi
  · exact secondSkip h hi

end TM17.Gap
#print axioms TM17.Gap.onward
#print axioms TM17.Gap.nextRow
#print axioms TM17.Gap.correctMerge
#print axioms TM17.Gap.secondSkip
#print axioms TM17.Gap.smallWitness
