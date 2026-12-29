import CapTrial
/-! Split encoding of a right argument q.  The delimiter in the
payload contributes 1 to q, even if the last run is empty. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
namespace TM17.Cap

/-- Four instructions suffice to enter the right test and reset after success.
The other eight controller instructions are parameters. -/
def ctl (o : Hole) : Hole
  | 3 => (some (true,true,12),(o 3).2)
  | 12 => (some (false,false,14),some (false,true,11))
  | 14 => ((o 14).1,some (true,false,1))
  | i => o i

def payload (u v : ℕ) (r : Bits) : Bits := one (u+1) (false::one v (false::r))

def entry (n cap : ℕ) (l r : Bits) := trial (cap-1) (n-cap-1) l r
def time (n cap : ℕ) := trialCost (cap-1) (n-cap-1)

variable {n d p q a u v : ℕ} (o : Hole)

theorem test (lo : 1≤d) (hi : d<n) (l r : Bits) :
    ∃ a, Marker n d a ∧
    Go (table o) (time n d) (entry n d l r) (gate n a l r) :=
  trials o (d-1) (n-d-1) n d (by omega) (by omega) (by intros;omega) l r

theorem passPrime (hp : p.Prime) (lo : 1≤d) (hi : d<p) (l r : Bits) :
    Go (table o) (time p d) (entry p d l r) (gate p 0 l r) := by
  obtain ⟨a,m,g⟩ := test o lo hi l r
  have eq := (m.zero hi (fun h => False.elim (h hp))).mpr hp
  rwa [eq] at g

theorem full (hn : 2≤n) : Adequate n (n-1) := by
  intro bad
  by_contra! none
  apply bad
  exact Nat.prime_def_lt'.mpr ⟨hn,fun d ge lt => none d ge (by omega)⟩

theorem evenCap (he : 2 ∣ n) (ge : 2≤d) : Adequate n d :=
  fun _ => ⟨2,by omega,ge,he⟩

theorem rejected (hi : d<n) (lo : 1≤d) (enough : Adequate n d)
    (bad : ¬n.Prime) (l r : Bits) :
    ∃ a, Marker n d (a+1) ∧
    Go (table o) (time n d) (entry n d l r) (gate n (a+1) l r) := by
  obtain ⟨a,m,g⟩ := test o lo hi l r
  cases a with
  | zero => exact False.elim (bad ((m.zero hi enough).mp rfl))
  | succ a => exact ⟨a,m,g⟩

theorem entry_raw (lo : 1≤d) (hi : d<n) (l r : Bits) :
    entry n d l r = R 1 (one d (false::one (n-d) (false::l))) (false::r) := by
  unfold entry trial
  rw [show d-1+1=d by omega,show n-d-1+1=n-d by omega]

theorem startRight (eq : q=u+v+2) (p : ℕ) (l r : Bits) :
    Go (table (ctl o)) (q+1) (gate p 0 l (payload u v r))
      (entry q (q-1) (one p (false::l)) r) := by
  let x := false::true::false::one p (false::l)
  let y := false::one v (false::r)
  have first : Go (table (ctl o)) 2 (gate p 0 l (payload u v r))
      (R 11 x (one u y)) := rfl
  have scan := Go.sweepR (show act (table (ctl o)) 11 true=some (true,true,11) from rfl)
    u x y
  have mid : Go (table (ctl o)) 1 (R 11 (one u x) y)
      (R 1 (one (u+1) x) (one v (false::r))) := rfl
  have endScan := Go.sweepR (show act (table (ctl o)) 1 true=some (true,true,1) from rfl)
    v (one (u+1) x) (false::r)
  unfold one at endScan
  rw [rep_add,show v+(u+1)=q-1 by omega] at endScan
  rw [entry_raw (by omega) (by omega),show q-(q-1)=1 by omega]
  exact (((first.plus scan).plus mid).plus endScan).time (by omega)

theorem reset (hp : 1≤p) (hq : 1≤q) (l r : Bits) :
    Go (table (ctl o)) 3 (gate q 0 (one p (false::l)) (false::r))
      (entry (p+q) q l (true::false::r)) := by
  rw [entry_raw hq (by omega),show p+q-q=p by omega]
  rfl

def gain (p q d : ℕ) := time p d + (q+1) + time q (q-1) + 3

theorem doublePrime (hp : p.Prime) (hq : q.Prime) (lo : 1≤d) (hi : d<p)
    (eq : q=u+v+2) (l r : Bits) :
    Go (table (ctl o)) (gain p q d) (entry p d l (payload u v (false::r)))
      (entry (p+q) q l (true::false::r)) := by
  have := hp.two_le
  exact (((passPrime (ctl o) hp lo hi l _).plus (startRight o eq p l (false::r))).plus
    (passPrime (ctl o) hq (by omega) (by omega) _ _)).plus
      (reset o (by omega) (by omega) l r)

theorem nextEven (hp : p.Prime) (hq : q.Prime) (lo : 1≤d) (hi : d<p)
    (he : 2 ∣ p+q) (eq : q=u+v+2) (l r : Bits) :
    ∃ a, Marker (p+q) q (a+1) ∧
    run (table (ctl o)) (view (entry p d l (payload u v (false::r))))
      (gain p q d + time (p+q) q) =
      some (view (gate (p+q) (a+1) l (true::false::r))) := by
  have := hp.two_le
  have ql := hq.two_le
  have bad : ¬ (p+q).Prime :=
    fun h => (Nat.prime_def_lt'.mp h).2 2 (by omega) (by omega) he
  obtain ⟨a,m,g⟩ := rejected (ctl o) (by omega) (by omega)
    (evenCap he ql) bad l (true::false::r)
  exact ⟨a,m,iterate_sound ((doublePrime o hp hq lo hi eq l r).plus g)⟩

end TM17.Cap
#print axioms TM17.Cap.startRight
#print axioms TM17.Cap.doublePrime
#print axioms TM17.Cap.nextEven
