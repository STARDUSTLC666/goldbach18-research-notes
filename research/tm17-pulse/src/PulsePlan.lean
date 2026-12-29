import FixedFrame
import BeaconPulse
/-! Sparse input schedule, adapted from R81 BeaconPlan by STARDUSTLC666.
The line sequence remains unchanged. The first column of a wide block
can now be cleared when n+1 is prime. The next candidate starts at q=4. -/
set_option autoImplicit false
set_option maxHeartbeats 2500000
namespace TM17.Beacon.Pulse
open Plan (wide line linear stepLine wideIff)
open Window (width outside transport)
variable (f : ℕ → Bool) {i j k t m : ℕ}

def block (i : ℕ) (r : Bits) : Bits :=
  if wide f (line f i) then
    decide (line f i+1).Prime :: false :: true :: true :: r
  else short r

def prefixAt (i : ℕ) : ℕ → Bits → Bits
  | 0, r => r
  | k+1, r => block f i (prefixAt (i+1) k r)

theorem prefixAdd (i k d : ℕ) (r : Bits) :
    prefixAt f i (k+d) r = prefixAt f i k (prefixAt f (i+k) d r) := by
  induction k generalizing i with
  | zero => rw [Nat.zero_add,Nat.add_zero]; rfl
  | succ k ih =>
    rw [Nat.succ_add,prefixAt,prefixAt,ih,show i+1+k=i+(k+1) by omega]

theorem prefixBits {a b : ℕ} (ha : j<2*a) (hb : j<2*b) (i : ℕ) (r s : Bits) :
    (prefixAt f i a r)[j]? = (prefixAt f i b s)[j]? := by
  induction a generalizing b i j with
  | zero => omega
  | succ a ih =>
    cases b with
    | zero => omega
    | succ b =>
      rw [prefixAt,prefixAt,block,block]
      split
      · rcases j with _|_|_|_|j
        all_goals first | rfl | exact ih (j:=j) (b:=b) (by omega) (by omega) (i+1)
      · rcases j with _|_|j
        all_goals first | rfl | exact ih (j:=j) (b:=b) (by omega) (by omega) (i+1)

theorem prefixLength (i k : ℕ) :
    (prefixAt f i k []).length + line f i = line f (i+k) := by
  induction k generalizing i with
  | zero => simp [prefixAt]
  | succ k ih =>
    have h := ih (i+1)
    rw [show i+1+k=i+(k+1) by omega,stepLine f i] at h
    rw [prefixAt,block]
    split <;> rename_i e
    · rw [ite_eq_left e] at h
      simp only [List.length_cons]
      omega
    rw [ite_eq_right e] at h
    simp only [short,List.length_cons]
    omega

def input : Config 17 := (1,fun z =>
  (outside true false (entry 6 (prefixAt f 0 z.toNat []))).2 z)

theorem agree (k : ℕ) (z : ℤ) (hz : z≤6+2*(k:ℤ)) :
    (input f).2 z=(outside true false (entry 6 (prefixAt f 0 k []))).2 z := by
  cases z with
  | negSucc j => rfl
  | ofNat j =>
    change (j:ℤ)≤_ at hz
    by_cases small : j≤6
    · have cases : j=0 ∨ j=1 ∨ j=2 ∨ j=3 ∨ j=4 ∨ j=5 ∨ j=6 := by omega
      rcases cases with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
    obtain ⟨d,rfl⟩ : ∃ d,j=d+7 := ⟨j-7,by omega⟩
    exact congrArg (fun z : Option Bool => z.getD false)
      (prefixBits f (a:=d+7) (b:=k) (j:=d) (by omega) (by omega) 0 [] [])

theorem localHalt (h : t≤6+2*k) :
    run machine (input f) t=none ↔ run machine (outside true false (entry 6 (prefixAt f 0 k []))) t=none :=
  locality rfl (fun z hz => agree f k z (by omega))

def startQ : ℕ → ℕ
  | 0 => 3
  | i+1 => if (line f i+1).Prime then 4 else 3

def stage (i : ℕ) (r : Bits) :=
  point (line f i-startQ f i) (startQ f i) [] r

theorem ready (i : ℕ) :
    2≤line f i-startQ f i ∧ 2≤startQ f i ∧
    line f i-startQ f i+startQ f i=line f i ∧
    (Remaining (line f i-startQ f i) (startQ f i) ↔ Has (line f i)) := by
  have hn := (linear f i).1
  cases i with
  | zero => exact ⟨by change 2≤6-3;decide,by change 2≤3;decide,rfl,Beacon.start (by decide : 6≤6)⟩
  | succ i =>
    rw [startQ]
    split
    · exact ⟨by omega,by decide,by omega,four (by omega)⟩
    exact ⟨by omega,by decide,by omega,Beacon.start (by omega)⟩

theorem rowCore (ok : Has (line f i)) :
    ∃ t, 0<t ∧ ∀ r, Go machine t (stage f i (block f i r))
      (stage f (i+1) r) := by
  obtain ⟨hp,hq,eq,g⟩ := ready f i
  have yes := g.mpr ok
  obtain ⟨hn,_,ev⟩ := linear f i
  have he : 2∣line f i-startQ f i+startQ f i := by rwa [eq]
  unfold stage block
  rw [stepLine,startQ]
  by_cases prime : (line f i+1).Prime
  · have w := (wideIff f _).mpr (.inl prime)
    obtain ⟨u,pos,path⟩ := completePulse hp hq he (by rwa [eq]) yes []
    rw [eq] at path
    simp only [w,ite_true,decide_eq_true prime,ite_eq_left prime]
    exact ⟨u,pos,path⟩
  rw [ite_eq_right prime]
  by_cases w : wide f (line f i)=true
  · obtain ⟨u,pos,path⟩ := complete hp hq he yes []
    rw [eq] at path
    simp only [w,ite_true,decide_eq_false prime,show line f i+4-3=line f i+1 by omega]
    exact ⟨u,pos,path⟩
  obtain ⟨u,pos,path⟩ := completeTwo hp hq (by omega) he (by rwa [eq]) yes []
  rw [eq] at path
  simp only [ite_eq_right w,show line f i+2-3=line f i-1 by omega]
  exact ⟨u,pos,path⟩

theorem oneRow (ok : Has (line f i)) :
    ∃ t, 2≤t ∧ ∀ r, Go machine t (stage f i (block f i r))
      (stage f (i+1) r) := by
  obtain ⟨u,pos,g⟩ := rowCore f ok
  refine ⟨u,?_,g⟩
  by_contra! lt
  obtain rfl : u=1 := by omega
  have h := g []
  change some _=some _ at h
  exact absurd (show (12:Fin 17)=1 from congrArg Tape.s (Option.some.inj h)) (by decide)
theorem path (yes : ∀ j, i≤j → j<i+k → Has (line f j)) :
    ∃ t, 2*k≤t ∧ ∀ r, Go machine t (stage f i (prefixAt f i k r))
      (stage f (i+k) r) := by
  induction k generalizing i with
  | zero => exact ⟨0,by simp,fun r => Go.refl _ _⟩
  | succ k ih =>
    obtain ⟨u,hu,first⟩ := oneRow f (yes i le_rfl (by omega))
    obtain ⟨v,hv,last⟩ := ih (i:=i+1) (fun j a b => yes j (by omega) (by omega))
    rw [show i+(k+1)=i+1+k by omega]
    refine ⟨u+v,?_,fun r => (first _).plus (last r)⟩
    omega

theorem lenRun (x : Bool) (n : ℕ) (l : Bits) : (rep x n l).length=n+l.length := by
  induction n with
  | zero => rw [Nat.zero_add]; rfl
  | succ n ih => rw [rep_succ,List.length_cons,ih];omega

theorem widthPoint {p : ℕ} (hp : 2 ≤ p) (q : ℕ) (l r : Bits) :
    width (point p q l r) = p+q+6+l.length+r.length := by
  simp only [width,point,pair,R,List.tail_cons,zero,lenRun,List.length_cons]
  omega

theorem widthStage (j : ℕ) (r : Bits) :
    width (stage f j r)=line f j+6+r.length := by
  obtain ⟨a,_,e,_⟩ := ready f j
  rw [stage,widthPoint a,e,List.length_nil,Nat.add_zero]

theorem framePath {u : ℕ} (g : ∀ r, Go machine u (stage f 0 (prefixAt f 0 k r))
    (stage f k r)) (r : Bits) :
    run machine (outside true false (stage f 0 (prefixAt f 0 k r))) u =
      some (outside true false (stage f k r)) := by
  apply transport true false (g r)
  have e := prefixLength f 0 k
  rw [Nat.zero_add] at e
  have app (j i : ℕ) : prefixAt f i j r = prefixAt f i j [] ++ r := by
    induction j generalizing i with
    | zero => rfl
    | succ j ih =>
      rw [prefixAt,prefixAt,ih,block,block]
      split <;> rfl
  rw [widthStage,widthStage,app,List.length_append]
  omega

theorem exhaustedLeft {p q : ℕ} (hp : 2≤p) (hq : 2≤q) (bad : ¬Remaining p q) (l : Bits) :
    ∃ t, ∀ r, HaltAt (outside true false (point p q l r)) t := by
  induction p using Nat.strong_induction_on generalizing q with
  | ind p ih =>
    have ng : ¬(p.Prime ∧ q.Prime) := fun g => bad ⟨p,q,g.1,g.2,rfl,le_rfl⟩
    by_cases eq : p=2
    · subst p
      refine ⟨endTime q,fun r => ⟨_,transport true false
        (edge hq (fun h => ng ⟨by decide,h⟩) l r) ?_,rfl⟩⟩
      rw [widthPoint (by decide)]
      simp only [width,stopWord,R,List.tail_cons,zero,lenRun,List.length_cons]
      omega
    obtain ⟨i,_,first⟩ := decline (by omega : 3≤p) hq ng l
    obtain ⟨j,last⟩ := ih (p-1) (by omega) (q:=q+1)
      (by omega) (by omega) (fun h => bad ((remove hp ng).mpr h))
    refine ⟨i+j,?_⟩
    intro r
    have a := transport true false (first r) (by
      rw [widthPoint hp,widthPoint (by omega)];omega)
    unfold HaltAt
    rw [run_add,a,Option.bind_some]
    exact last r


def start : Config 17 := (0,(input f).2)

theorem startIff (t : ℕ) : HaltAt0 (start f) t ↔ HaltAt (input f) t := haltAt0Iff (input f) t

theorem firstStop (bad : ¬Has (line f k)) (past : ∀ j<k, Has (line f j)) :
    ∃ t, HaltAt0 (start f) t := by
  obtain ⟨lo,_,he⟩ := linear f k
  obtain ⟨u,_,g⟩ := path f (k:=k) (i:=0) (fun j _ h => past j (by omega))
  rw [Nat.zero_add] at g
  obtain ⟨hp,hq,_,yes⟩ := ready f k
  obtain ⟨v,stop⟩ := exhaustedLeft hp hq (mt yes.mp bad) []
  let t := u+v
  have top := framePath f (k:=k) g (prefixAt f k t [])
  obtain ⟨y,yPath,yDead⟩ := stop (prefixAt f k t [])
  have h := haltIff.mp (show HaltAt (outside true false (stage f 0
      (prefixAt f 0 k (prefixAt f k t [])))) t from
    ⟨y,by unfold t; rw [run_add,top,Option.bind_some];exact yPath,yDead⟩)
  change run machine (outside true false (entry 6 (prefixAt f 0 k (prefixAt f k t [])))) t≠none ∧
      run machine (outside true false (entry 6 (prefixAt f 0 k (prefixAt f k t [])))) (t+1)=none at h
  rw [show prefixAt f 0 k (prefixAt f k t []) = prefixAt f 0 (k+t) [] by
    rw [prefixAdd f 0 k t,Nat.zero_add]] at h
  exact ⟨t,(startIff f t).mpr (haltIff.mpr
    ⟨fun e => h.1 ((localHalt f (k:=k+t) (by omega)).mp e),
      (localHalt f (k:=k+t) (by omega)).mpr h.2⟩)⟩


theorem lower (hit : HaltAt0 (start f) t) (past : ∀ j<k, Has (line f j)) :
    2*k+1 ≤ t := by
  obtain ⟨u,hu,g⟩ := path f (k:=k) (i:=0) (fun j _ h => past j (by omega))
  rw [Nat.zero_add] at g
  have dead := (localHalt f (k:=k+t) (by omega : t+1≤6+2*(k+t))).mp
    (haltIff.mp ((startIff f t).mp hit)).2
  rw [prefixAdd,Nat.zero_add] at dead
  have step1 : run machine (outside true false (stage f k (prefixAt f k t []))) 1≠none := by
    intro h
    contradiction
  have alive := afterSuccess (framePath f (k:=k) g (prefixAt f k t [])) step1
  by_contra! early
  exact earlier alive (by omega : t+1≤u+1) dead

theorem searchIff :
    (∃ t, HaltAt0 (start f) t) ↔ ∃ j, ¬Has (line f j) := by
  classical
  constructor
  · rintro ⟨t,hit⟩
    by_contra! good
    have a := lower f (k:=t) hit (fun j _ => good j)
    have b := linear f t
    omega
  intro h
  exact firstStop f (Nat.find_spec h)
    (fun j e => by_contra (fun no => Nat.find_min h e no))

theorem timed (hit : HaltAt0 (start f) t) :
    ∃ k, Bad (line f k) ∧ (∀ j<k, Has (line f j)) ∧ line f k≤2*t+4 := by
  classical
  have h := (searchIff f).mp ⟨t,hit⟩
  let k := Nat.find h
  obtain ⟨lo,_,he⟩ := linear f k
  have past (j : ℕ) (lt : j<k) : Has (line f j) := by
    by_contra no
    exact Nat.find_min h lt no
  exact ⟨k,⟨by omega,⟨line f k/2,by omega⟩,
    fun p q hp hq eq => Nat.find_spec h ⟨p,q,hp,hq,eq⟩⟩,past,by have := lower f hit past;omega⟩


theorem sameSearch :
    (∃ t, HaltAt0 (start f) t) ↔ ∃ t, HaltAt0 (Plan.start f) t := by
  rw [searchIff,Plan.searchIff]

theorem exactSpec :
    ((∃ t, HaltAt0 (start Plan.marked) t) ↔ ∃ m, Bad m) ∧
    (∀ t, HaltAt0 (start Plan.marked) t → ∃ m, Bad m ∧ m≤2*t+4) := by
  refine ⟨(sameSearch Plan.marked).trans Plan.singleIff,?_⟩
  intro u h
  obtain ⟨_,bad,_,bound⟩ := timed _ h
  exact ⟨_,bad,bound⟩

end TM17.Beacon.Pulse
#print axioms TM17.Beacon.Pulse.oneRow
#print axioms TM17.Beacon.Pulse.sameSearch
#print axioms TM17.Beacon.Pulse.exactSpec
